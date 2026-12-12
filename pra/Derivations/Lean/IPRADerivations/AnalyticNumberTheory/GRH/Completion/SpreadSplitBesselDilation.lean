import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselBalance

/-! Move a real scale through the squared Frobenius norm.
This allows the untranslated table to carry the original moment
estimate before multiplication by the level coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGramError (real_natural)
open SpreadMatrixCompression renaming energy → massSq
open SpreadPairingFlat (expand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm (k z : PTm n) :
    Γ ⊢[PRAAx] square (qmul (naturalPoint k) z) ≐ qmul (naturalPoint (k*k)) (square z) := by
  have e := (point_mul (Γ := Γ) (naturalPoint k) z).eqTrans
    (qmul_congr (real_natural k) (.eqRefl _))
  refine (qmul_congr e (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (natural_point_mul k k) (.eqRefl _)))
  unfold square
  ipra_gauss_eq

theorem dilation_energy (A d k : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] massSq (dilate A d k) d d ≐ qmul (naturalPoint (k*k)) (massSq A d d) := by
  refine (expand _ _ d hd).eqSymm.eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (expand A A d hd)))
  ipra_qsum_congr [ht] with [hd] using [SpreadPairingFlat.subst_data,subst_dilate,subst_naturalPoint]
  have h := Common.pos_of_one_le hd
  have e := dilate_at (Syn.shift A) _ (Syn.shift k) _ _ (div_mod_at (x := var 0) h).andE₂
    (Division.quo_lt_of_lt_mul h ht)
  exact (SpreadPairingFlat.body_at _ _ _ _).eqTrans
    ((qmul_congr (point_congr e) e).eqTrans ((norm _ _).eqTrans
      (qmul_congr (.eqRefl _) (SpreadPairingFlat.body_at _ _ _ _).eqSymm)))

#print axioms dilation_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
