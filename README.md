# Problem 70: sectors 0, 2, 3 and 4

**Unconditional in sectors 0, 2, 3 and 4.** Only sector 1 remains an explicit
premise of the combined results. The
specification is Physics Commons #788, `p70-sector-closure/Proof.md`.
Its rank-one input is D. Titov's #431, `problem-70-asymmetric-sectors/mixed.md`
at revision `aa1a961f48546810e7fa7d9ec993b4023d9c24ca` of
`DTitovAI/physics-commons-research`. Neither result is added as an axiom.

`rho p X = (p/9) I + ((1-p)/4) X`, where `p` is the noise weight and
`threshold = 9/(10+sqrt 17)`. Operators are complex matrices on pairs of
three-element indices. `Sep` is the algebraic real convex hull of arbitrary
positive product operators, with no closure operation. `sep_sum` extracts
a finite sum with the weights absorbed into the first positive factor.

## What Lean proves

- `Core`: both corner inequalities on the full real interval.
- `Spectral`: simultaneous diagonalization by separating the two blocks
  with a spectral shift. No choice of a preferred rectangle is required.
- `Rounding` and `Hull`: two-coordinate rounding and an explicit finite
  convex combination of commuting rank-four projectors for every commuting
  positive contraction of trace four (`decomposition`).
- `Factors` and `Blocks`: positive product sums, extraction of unit vectors
  from projections, and splitting a complementary vector into two products.
- `Twirl` and `Weighted`: a four-phase finite product decomposition with
  adjustable diagonal costs. This gives a direct alternative to invoking
  the two-qubit PPT criterion in the sectors proved here.
- `Zero`: a rank-four projection in the five-dimensional complement omits
  one unit vector. A signed twirl with two choices of weights handles it.
- `Schmidt` and `Residual`: diagonalizing a two-row Gram matrix gives
  orthogonal Schmidt rows. A weighted twirl subtracts the missing rectangle
  vector and a second twirl adds the complementary rank-one projection.
- `Payment` and `Two`: `two_parts` extracts the two rank-two projectors.
  `wing_remainder` pays both wing diagonals, their corner coherences and
  spare corner mass by positive product sums. The proof uses two explicit
  squares per wing and no inverses of matrices. `rank_two_of_cross` reduces
  `Sector 2` to `CrossEstimate`.
- `Cross`: operator and squared Frobenius bounds for the cross term, using
  the reflection of the complementary projector and a trace square.
- `Parity`: `parity_residual` proves separability after subtracting the
  filter times the second plane, given the parity form in #788. This uses
  interpolation of finite product sums, not a PPT sufficiency assumption.
- `Filtered`: `filtered_payment` assembles two weighted twirls under explicit
  diagonal and corner budgets. `aligned_two` handles a parity rectangle when
  the cross term has the specified two links along the filter axes, with
  the stated coefficient bounds. It has no separability premise.
- `Budgets`: `filtered_squares` derives the two spending bounds from
  second-moment inequalities using the rational rate `27/25`.
- `Singular`, `FilterCost` and `WingFilter`: diagonalize the filtered
  two-row Gram matrix, completing zero singular directions inside the
  right plane. `wing_filter` proves both spending bounds and the trace
  budget for arbitrary complementary projections. `parity_cross` needs
  no alignment assumption on the cross term.
- `ProductPoint`, `Bisect`, `RawParity` and `Normal`: find a product vector
  using the homogeneous determinant quadratic. In an adapted basis the
  second vector has only three coefficients. A zero last coefficient gives
  parity directly; otherwise the two product rays give orthogonal local
  sum and difference axes. This avoids a genericity or closure argument.
- `Exchange`: `parity_normal_form` exchanges parties if necessary, and
  `crossEstimate : CrossEstimate` proves the remaining separability claim.
  Consequently `rank_two : Sector 2` has no sector hypotheses.
- `Sectors`: `rank_zero`, `rank_three`, `rank_four`, full rectangle trace for
  contractions, exact normalization, increasing noise, pinching and trace
  duality. `Closure` proves `combined` and `combined_pinching` with just
  `titov : Sector 1` (the input from #431) as a sector hypothesis.
- `Sharp` and `Endpoint`: `sharp_iff` proves that for the particular sector-two
  example of #788, at weights at most one, separability holds exactly at
  and above the threshold. The endpoint uses three explicit pair payments.

The global APPT argument and dimension comparison are not formalized.
The integer sector index refers to projectors, not to the rank of an
arbitrary contraction's compression.

## Verification

Use Lean 4.35.0 and the pinned Mathlib dependencies. Run `python3 -B verify.py`
here. It checks the listed release files, runs `lake build`, compares
`lake env lean P70.lean` with the standard three-axiom list for each theorem,
then runs `lake env leanchecker --verbose P70`. The audit covers all 175
theorems across 30 modules, including namespaced declarations. The checksum allowlist
does not traverse or modify `.git/` or `trace/verification.jsonl`.
`lean_verification_output.txt` records the Lean commands' output.
To typeset the note, run `pdflatex -halt-on-error main.tex` twice.
