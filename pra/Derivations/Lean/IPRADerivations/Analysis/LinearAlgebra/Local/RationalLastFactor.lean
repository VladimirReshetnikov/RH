import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledSolve
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting

/-! # Valuation of the last local invariant factor

The scalar needed to clear the inverse of an integral matrix
costs at most the valuation of its determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.Analysis.RationalLocalInversion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalLocalLifting (diagValSum_tail_ge_mul)
open RationalLocalSmith (smithS local_smith_integral local_smith_square_det_val)
open RationalMatrixAlgebra (integralRect cell_congr)
open RationalPrimeValuation (value nonzero subst_nonzero)
open RationalPrimeValuationOrder (zle_refl zle_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B m : PTm n}

theorem lastFactor_le (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] integralRect p B m m) (nz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] zle (value p (lastFactor p B m)) (value p (determinant B m)) := by
  let S := smithS p B m m
  let d := value p (cell S (pred m) (pred m))
  have e : Γ ⊢[PRAAx] pred m + one ≐ m :=
    (succ_eq_add_one _).eqSymm.eqTrans (Common.pos_of_one_le hm).eqSymm
  have h := local_smith_integral p B m m hp hb
  have det := (local_smith_square_det_val p B m hp hb nz).andE₂
  refine zle_congr (ZT.derive ?_) det.eqSymm
    (diagValSum_tail_ge_mul p S m (pred m) one d hp (le_congr e.eqSymm (.eqRefl _) (le_refl m)) h ?_)
  · simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul]
    rfl
  · have hn := lastFactor_nonzero hp hm hb nz
    unfold lastFactor at hn
    ipra_enter [hi] with [hn,hp] using [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,subst_cell,subst_nonzero,RationalLocalSmith.subst_smithS]
    ipra_scope i sh Δ shifting [p,B,m]
    let S' := smithS p' B' m' m'
    have ez := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
    have ei := (congrAdd (.eqRefl (pred m')) ez).eqTrans (add_zero _)
    have ec := cell_congr (.eqRefl S') ei ei
    have law := RationalPrimeValuation.congr_value p' _ _ hp hn (RationalDivision.rationalEq_of_eq ec)
    simp only [d,S,RationalPrimeValuation.subst_value,subst_cell,PTm.subst_pred,
      RationalLocalSmith.subst_smithS]
    exact zle_congr (ZT.derive rfl) law.andE₂.eqSymm (zle_refl (value p' (cell S' (pred m') (pred m'))))

#print axioms lastFactor_le

end LeanProofs.IPRA.Analysis.RationalLocalInversion
