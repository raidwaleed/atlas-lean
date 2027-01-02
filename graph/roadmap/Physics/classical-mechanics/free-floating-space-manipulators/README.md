# Free-floating space manipulators

Kinematics, momentum conservation, nonholonomic reorientation, Generalized Jacobian dynamics, and reactionless control of open-chain robotic manipulators mounted on unactuated spacecraft bases in microgravity: partitioned inertia matrices, barycentric reduction, geometric phase from cyclic joint motion, Umetani–Yoshida Generalized Jacobian Matrix (GJM), dynamic singularities and path-dependent workspaces, Schur-complement reduced dynamics, Reaction Null-Space (RNS), and tumbling-satellite capture.

## Kinematics, inertia, and microgravity momentum conservation

- [Free-floating space manipulator kinematics and base–manipulator Jacobians](free-floating-space-manipulator-kinematics-and-jacobians.md)
- [Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)
- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Nonholonomic attitude drift and controllability

- [Non-integrability of angular momentum conservation for spatial free-floating manipulators](non-integrability-of-angular-momentum-conservation.md)
- [Nonholonomic base-attitude drift (geometric phase) from cyclic joint motion](nonholonomic-base-attitude-drift-from-cyclic-joint-motion.md)
- [Global controllability and Brockett obstruction for free-floating spacecraft reorientation](controllability-and-brockett-obstruction-of-free-floating-reorientation.md)

## Generalized Jacobian, dynamic singularities, and reduced dynamics

- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)
- [Dynamic singularities versus kinematic singularities of free-floating space manipulators](dynamic-singularities-versus-kinematic-singularities.md)
- [Path-independent and path-dependent workspaces of free-floating manipulators](path-dependent-and-path-independent-workspaces.md)
- [Reduced joint-space dynamics and Schur-complement inertia of a free-floating manipulator](reduced-free-floating-manipulator-dynamics-and-schur-complement.md)

## Reactionless manipulation, resolved-motion-rate control, and capture

- [Reaction null-space (RNS) of a redundant free-floating space manipulator](reaction-null-space-definition-and-existence.md)
- [Reactionless manipulation theorem: zero base-attitude disturbance via the reaction null-space](reactionless-manipulation-zero-base-attitude-disturbance.md)
- [Resolved-motion-rate control via the Generalized Jacobian Matrix](resolved-motion-rate-control-via-generalized-jacobian.md)

### Capture of a tumbling satellite

The results derived here separate two questions. What impulse makes the grasp twists agree at contact? What momentum remains to be redistributed afterwards? The impulse depends on the difference of the incoming twists, whereas the total momentum is the sum of the vehicles' momenta. Matching twists avoids an impulse but need not leave the joined system at rest.

- [Inertias for a rigid satellite grasp](rigid-grasp-inertias.md)
- [Impulse and velocity at rigid satellite capture](rigid-capture-impulse-and-velocity.md)
- [Kinetic energy lost in a rigid satellite grasp](rigid-grasp-energy-loss.md)
- [Linear and angular momentum across satellite capture](satellite-capture-momentum-balance.md)
- [Reactionless momentum allocation after capture](post-capture-momentum-allocation.md)

The allocation problem concerns internal redistribution rather than unloading the whole system with an external wrench. How can the arm and wheels share angular momentum at zero base angular velocity, and which joint motions can be damped without disturbing that balance?

## Related topics

- [Robot kinematics](../robot-kinematics/README.md): rigid motions, screw exponentials, and space Jacobians
- [Robot dynamics and control](../robot-dynamics-and-control/README.md): open-chain manipulator equations, Pfaffian nonholonomic dynamics, and operational-space null-space control
- [Nonlinear controllability and stabilisation](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/README.md): Rashevskii–Chow theorem and Brockett's obstruction
