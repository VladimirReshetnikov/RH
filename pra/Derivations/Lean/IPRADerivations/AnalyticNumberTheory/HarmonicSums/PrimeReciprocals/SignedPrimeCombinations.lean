import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFiniteValues

/-! # Monotonicity of sums of signed prime charges -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr zle_refl zle_trans zle_add zle_scale)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant)

variable {Γ : List (Fm PTm 1)} {A B C D : ZB} {N : PTm 1}

theorem prime_refl (A : ZB) (N : PTm 1) : Γ ⊢[PRAAx] primeMajorant A A N := by
  unfold primeMajorant
  ipra_enter [_hi,_hp]
  exact zle_refl _

theorem prime_trans (h : Γ ⊢[PRAAx] primeMajorant A B N)
    (k : Γ ⊢[PRAAx] primeMajorant B C N) : Γ ⊢[PRAAx] primeMajorant A C N := by
  unfold primeMajorant
  ipra_enter [_hi,_hp]
  exact zle_trans (step_of_all h) (step_of_all k)

theorem prime_combine (u : PTm 1) (h : Γ ⊢[PRAAx] primeMajorant A B N)
    (k : Γ ⊢[PRAAx] primeMajorant C D N) :
    Γ ⊢[PRAAx] primeMajorant (combine A C u) (combine B D u) N := by
  unfold primeMajorant
  ipra_enter [_hi,_hp]
  refine zle_congr (ZT.toZ_eq (combine_at A C u (var 0) (var 1))).symm
    (ZT.toZ_eq (combine_at B D u (var 0) (var 1))).symm ?_
  exact zle_add (step_of_all h) (zle_scale _ (step_of_all k))

theorem finite_arch (t : PTm 2) (m : PTm 1) :
    ZT.toZ Γ ((finiteValues t).archSum m) = 0 :=
  ZB.toZ_sum_zeroB m (var 0)

#print axioms prime_trans
#print axioms prime_combine
#print axioms finite_arch

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
