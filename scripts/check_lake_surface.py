#!/usr/bin/env python3
"""Keep the root Lake build graph to its libraries, globs and pins."""

from __future__ import annotations

import json
import re
import sys
import tomllib
from pathlib import Path
from typing import NoReturn

# The only tags of a release, besides `vX.Y.Z` itself, that a direct dependency may be pinned at: (name, repository,
# tag). The same list as in scripts/bump/pinned_bump.py, which says how to add one; a test compares the two. Write no
# release on its own here: a bump rewrites every "vX.Y.Z" in this file to the new release.
ALLOWED_FIX_TAGS: tuple[tuple[str, str, str], ...] = (
    ("Physlib", "leanprover-community/physlib", "v4.37.1-mathlib-compatible"),
)
# The repository of each direct dependency, as in scripts/bump/pinned_deps.json.
REPOSITORIES = {
    "mathlib": "leanprover-community/mathlib4",
    "cslib": "leanprover/cslib",
    "Physlib": "leanprover-community/physlib",
}


def fail(message: str) -> NoReturn:
    print(f"FAIL [build surface]: {message}", file=sys.stderr)
    raise SystemExit(1)


def release_of(name: str, repo: str | None, tag: object) -> object:
    """The release that tag *tag* of dependency *name* from *repo* counts as: `vX.Y.Z` for a `vX.Y.Z-<word>` in
    ALLOWED_FIX_TAGS, and any other value itself."""
    if not isinstance(tag, str) or (name, repo, tag) not in ALLOWED_FIX_TAGS:
        return tag
    release, _, word = tag.partition("-")
    return release if re.fullmatch(r"v\d+\.\d+\.\d+", release) and word and not word.startswith("rc") else tag


def check_manifest(tags: dict[str, str]) -> None:
    """Hold lake-manifest.json to the approved sources and commits, the direct dependencies to their lakefile
    *tags* by name."""
    path = Path("lake-manifest.json")
    try:
        with path.open() as manifest_file:
            manifest = json.load(manifest_file)
    except (OSError, json.JSONDecodeError) as error:
        fail(f"cannot read root lake-manifest.json: {error}")
    if not isinstance(manifest, dict):
        fail("root lake-manifest.json must contain an object")

    allowed_top_level = {
        "version",
        "packagesDir",
        "packages",
        "name",
        "lakeDir",
        "fixedToolchain",
    }
    extra_top_level = sorted(manifest.keys() - allowed_top_level)
    if extra_top_level:
        fail(f"unapproved manifest setting: {', '.join(extra_top_level)}")
    if manifest.get("name") != "atlas":
        fail("root manifest package must be atlas")
    if manifest.get("packagesDir") != ".lake/packages":
        fail("root manifest packagesDir must be .lake/packages")
    if manifest.get("lakeDir") != ".lake":
        fail("root manifest lakeDir must be .lake")

    expected_sources = {
        "mathlib": (
            "https://github.com/leanprover-community/mathlib4",
            "leanprover-community",
        ),
        "cslib": (
            "https://github.com/leanprover/cslib",
            "leanprover",
        ),
        "Physlib": (
            "https://github.com/leanprover-community/physlib",
            "",
        ),
        "plausible": (
            "https://github.com/leanprover-community/plausible",
            "leanprover-community",
        ),
        "LeanSearchClient": (
            "https://github.com/leanprover-community/LeanSearchClient",
            "leanprover-community",
        ),
        "importGraph": (
            "https://github.com/leanprover-community/import-graph",
            "leanprover-community",
        ),
        "proofwidgets": (
            "https://github.com/leanprover-community/ProofWidgets4",
            "leanprover-community",
        ),
        "aesop": (
            "https://github.com/leanprover-community/aesop",
            "leanprover-community",
        ),
        "Qq": (
            "https://github.com/leanprover-community/quote4",
            "leanprover-community",
        ),
        "batteries": (
            "https://github.com/leanprover-community/batteries",
            "leanprover-community",
        ),
        "Cli": ("https://github.com/leanprover/lean4-cli", "leanprover"),
    }
    packages = manifest.get("packages")
    if not isinstance(packages, list) or not all(
        isinstance(package, dict) for package in packages
    ):
        fail("root manifest packages must be an array of objects")

    names = [package.get("name") for package in packages]
    if not all(isinstance(name, str) for name in names):
        fail("every manifest package must have a string name")
    if len(names) != len(set(names)) or set(names) != set(expected_sources):
        fail("root manifest dependency set does not match pinned dependencies")

    allowed_package_keys = {
        "url",
        "type",
        "subDir",
        "scope",
        "rev",
        "name",
        "manifestFile",
        "inputRev",
        "inherited",
        "configFile",
    }
    commit = re.compile(r"[0-9a-f]{40}")
    for package in packages:
        name = package["name"]
        extra_keys = sorted(package.keys() - allowed_package_keys)
        if extra_keys:
            fail(f"manifest package {name} has unapproved fields: {', '.join(extra_keys)}")
        expected_url, expected_scope = expected_sources[name]
        if package.get("type") != "git" or package.get("url") != expected_url:
            fail(f"manifest package {name} must use its pinned public git source")
        if package.get("scope") != expected_scope:
            fail(f"manifest package {name} has the wrong scope")
        if package.get("subDir") is not None:
            fail(f"manifest package {name} must not redirect to a subdirectory")
        if package.get("manifestFile") != "lake-manifest.json":
            fail(f"manifest package {name} has an unapproved manifest path")
        if package.get("configFile") not in {"lakefile.lean", "lakefile.toml"}:
            fail(f"manifest package {name} has an unapproved Lake config path")
        revision = package.get("rev")
        if not isinstance(revision, str) or commit.fullmatch(revision) is None:
            fail(f"manifest package {name} is not pinned to a commit")

    mathlib = packages[names.index("mathlib")]
    if mathlib.get("inputRev") != tags["mathlib"] or mathlib.get("rev") != (
        "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
    ):
        fail("manifest Mathlib revision does not match lakefile.toml")
    if mathlib.get("inherited") is not False:
        fail("Mathlib must be the root package's direct dependency")
    cslib = packages[names.index("cslib")]
    if cslib.get("inputRev") != tags["cslib"] or cslib.get("rev") != (
        "96d264a41f1584f752bfc3f1542e13349eed8526"
    ):
        fail("manifest CSLib revision does not match lakefile.toml")
    if cslib.get("inherited") is not False:
        fail("CSLib must be a direct root dependency")
    physlib = packages[names.index("Physlib")]
    if physlib.get("inputRev") != tags["Physlib"] or physlib.get("rev") != (
        "7e1f558b2813a6cc03e7026f632e9ccae0f007d3"
    ):
        fail("manifest Physlib revision does not match lakefile.toml")
    if physlib.get("inherited") is not False:
        fail("Physlib must be a direct root dependency")
    if any(
        package.get("inherited") is not True
        for package in packages
        if package["name"] not in {"mathlib", "cslib", "Physlib"}
    ):
        fail("only Mathlib, CSLib, and Physlib may be direct root dependencies")


def main() -> None:
    path = Path("lakefile.toml")
    if Path("lakefile.lean").exists():
        fail("root lakefile.lean would override the audited lakefile.toml")
    try:
        with path.open("rb") as lakefile:
            config = tomllib.load(lakefile)
    except (OSError, tomllib.TOMLDecodeError) as error:
        fail(f"cannot read root lakefile.toml: {error}")

    allowed_top_level = {
        "name",
        "version",
        "keywords",
        "defaultTargets",
        "testDriver",
        "allowNonModules",
        "leanOptions",
        "require",
        "lean_lib",
    }
    extra_top_level = sorted(config.keys() - allowed_top_level)
    if extra_top_level:
        fail(f"unapproved root target or setting: {', '.join(extra_top_level)}")

    if config.get("defaultTargets") != [
        "MathlibExt",
        "CSLibExt",
        "PhyslibExt",
        "Domains",
        "WantedExt",
    ]:
        fail("root default targets must be MathlibExt, CSLibExt, PhyslibExt, Domains, and WantedExt")
    if config.get("testDriver") != "MathlibExtTest":
        fail("root test driver must be MathlibExtTest")

    expected_requirements = [
        {
            "name": "mathlib",
            "scope": "leanprover-community",
            "rev": "v4.37.1",
        },
        {
            "name": "cslib",
            "scope": "leanprover",
            "rev": "v4.37.1",
        },
        {
            "name": "Physlib",
            "git": "https://github.com/leanprover-community/physlib",
            "rev": "v4.37.1",
        },
    ]
    requirements = config.get("require")
    if not isinstance(requirements, list) or not all(
        isinstance(entry, dict) and isinstance(entry.get("name"), str) for entry in requirements
    ):
        fail("root requirements must be declared as an array of tables with a name")
    releases = [
        {**entry, "rev": release_of(entry["name"], REPOSITORIES.get(entry["name"]), entry.get("rev"))}
        for entry in requirements
    ]
    if releases != expected_requirements:
        fail("the root package may depend only on pinned public releases and the tags in ALLOWED_FIX_TAGS")

    expected_globs = {
        "CSLibExt": ["CSLibExt.+"],
        "CSLibExtTest": ["CSLibExtTest.+"],
        "MathlibExt": ["MathlibExt.+"],
        "MathlibExtTest": ["MathlibExtTest.+"],
        "PhyslibExt": ["PhyslibExt.+"],
        "PhyslibExtTest": ["PhyslibExtTest.+"],
        "Domains": ["Domains.+"],
        "DomainsTest": ["DomainsTest.+"],
        "WantedExt": ["WantedExt.+"],
    }
    libraries = config.get("lean_lib")
    if not isinstance(libraries, list) or not all(
        isinstance(library, dict) for library in libraries
    ):
        fail("root Lean libraries must be declared as an array of tables")

    names = [library.get("name") for library in libraries]
    if not all(isinstance(name, str) for name in names):
        fail("every root Lean library must have a string name")
    if len(names) != len(set(names)) or set(names) != set(expected_globs):
        fail(
            "root Lean libraries must be CSLibExt, CSLibExtTest, "
            "MathlibExt, MathlibExtTest, PhyslibExt, PhyslibExtTest, Domains, DomainsTest, and WantedExt"
        )

    allowed_library_keys = {"name", "srcDir", "globs", "leanOptions"}
    for library in libraries:
        name = library["name"]
        extra_keys = sorted(library.keys() - allowed_library_keys)
        if extra_keys:
            fail(f"{name} has unapproved build fields: {', '.join(extra_keys)}")
        if library.get("globs") != expected_globs[name]:
            fail(f"{name} must use only its matching source glob")
        # The libraries' sources are under library/, the test libraries' under library/tests/.
        src_dir = "library/tests" if name.endswith("Test") else "library"
        if library.get("srcDir") != src_dir:
            fail(f"{name} must keep its sources in {src_dir}/{name} (srcDir = \"{src_dir}\")")

    check_manifest({entry["name"]: entry["rev"] for entry in requirements})
    print("ok [build surface]: the root Lake build graph is the approved one.")


if __name__ == "__main__":
    main()
