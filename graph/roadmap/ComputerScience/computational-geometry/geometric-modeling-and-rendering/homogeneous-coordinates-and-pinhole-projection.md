# Homogeneous coordinates and pinhole projection

Points $(x, y, z) \in \mathbb{R}^3$ correspond to the homogeneous coordinates $[x : y : z : 1]$ in real projective 3-space, and a projective transformation is represented by a nonsingular $4 \times 4$ matrix. The basic pinhole camera with center at the origin and image plane $Z = f$ with $f > 0$ maps points $(x, y, z)$ with $z > 0$ to $(f x/z, f y/z)$. Central projection between two projective planes, neither containing the projection center, is a projectivity: it maps lines to lines and preserves collinearity, incidence, and cross-ratios of four collinear points, while ratios of lengths along a line are not invariant in general.

The pinhole projection maps every segment lying in the half-space $z > 0$ onto a segment of the image plane, a single point when the segment's line passes through the camera center $(0, 0, 0)$; it preserves collinearity and incidence but in general not ratios of lengths along a line, while it preserves the cross-ratio of four collinear points with $z > 0$ on any line that does not pass through the camera center.

## Sources

- R. Hartley and A. Zisserman, [*Multiple View Geometry in Computer Vision*, 2nd ed.](https://www.robots.ox.ac.uk/~vgg/hzbook/), Cambridge University Press, 2004, §3.1, pp. 65–66 (homogeneous 4-vectors and nonsingular $4 \times 4$ projectivities); §6.1, pp. 153–155, equations (6.1)–(6.2) (the basic pinhole camera); §2.3, pp. 33–36, and §2.5, pp. 44–46 (central projection, collinearity, incidence, and cross-ratio); and §2.4.4, p. 42 (failure of length-ratio invariance).
