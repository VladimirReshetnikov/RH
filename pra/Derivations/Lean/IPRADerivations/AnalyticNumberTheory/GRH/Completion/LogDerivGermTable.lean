import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermDisk

/-!
# From the table to the values it approximates

Notation as in `LogDerivGermDisk`. The table `P` approximates the values of a function (in the
application an L-function `L` and its derivative): at a point `z`, `X` stands for the true value
`L(z)` and `Y` for `L'(z)` (arbitrary Gaussian rationals). If the table has precision `p` at `z`,

    |P(z) - X| ≤ 2^-p,   |P'(z) - Y| ≤ 2^-p,   |X| ≥ 1/Dx,   |Y| ≤ My,

then, by `GaussianRationalQuotientPerturbation.quotient_distance` with the guard `|P(z)| ≥ 1/(2D)`
of `LogDerivGermDisk.guard_point`,

    |Y/X - P'(z)/P(z)| ≤ (2D + My·(2D·Dx))/2^p,

and with the germ error `2^-k` of `LogDerivGermDisk.germ_point` (`table_transfer`):

    |Y/X - G(z)| ≤ 2·2^-k   if   (2D + My·(2D·Dx))·2^k ≤ 2^p.

So the table precision must be `p ≥ k + log₂(2D·(1 + My·Dx))`, on top of the germ requirements
`16·M·D ≤ E` and `M·(2D)·2^k ≤ 2^(K+1)`.

Not proved here: the precision of the table at `z`, the lower bound for `X` and the cap for `Y` are
hypotheses (`tv`, `td`, `hX`, `hY`), as are the hypotheses of `LogDerivGermDisk.germ_point` and
the relation `tprec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical evaluate positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open FinitePolePilotChain (diskCap)
open LogDerivGermPoint (centre logGerm)
open LogDerivGermDisk (germ_point guard_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The germ against the values approximated by the table.** -/
theorem table_transfer (P d K L E M D k z X Y Dx My p : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K)))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z L E)
    (hDx : Γ ⊢[PRAAx] le one Dx) (hX : Γ ⊢[PRAAx] lower X one Dx) (hY : Γ ⊢[PRAAx] bounded Y My one)
    (tv : Γ ⊢[PRAAx] distanceBounded (evaluate P z) X one (unit p))
    (td : Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate P z) Y one (unit p))
    (tprec : Γ ⊢[PRAAx] le ((one*(two*D)+My*(two*D*Dx*one))*unit k) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (quotient Y X) (evaluate (logGerm P d K) z) (one+one) (unit k) := by
  have h2D := positive_product two D Common.one_le_two hD
  have guard := guard_point P d L E M D z hP hL hD hE cap margin room hc hz
  have pert := quotient_distance (GaussianRationalHornerDerivative.evaluate P z) Y (evaluate P z) X
    one one (two*D) Dx My (unit p) h2D hDx (unit_positive p) guard hX hY td tv
  have near := distance_radius_mono _ _ _ _ one (unit k) (unit_positive p) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm tprec) pert
  have germ := germ_point P d K L E M D k z hP hd hL hD hE cap margin room prec hc hz
  exact distance_triangle_same _ _ _ one one (unit k) (unit_positive k)
    (distance_symmetric _ _ _ _ (unit_positive k) near) germ

#print axioms table_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermTable
