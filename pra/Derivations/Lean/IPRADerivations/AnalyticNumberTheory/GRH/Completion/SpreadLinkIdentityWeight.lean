import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveInteger

/-! Recover a uniform integer upper bound on the identity translate
directly from the same deviation test used by the first moment. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRootAlgebra (re_scale re_one)
open GaussianRationalHorner (scalar_congr scalar_rescale)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadGramEntries (Coordinates)
open SpreadGramError (deviation subst_deviation)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixCompression (energy subst_energy)
open SpreadTranslatedUnitary (recorded)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslatedMoment (fourth subst_fourth)
open SpreadPositiveWeight (coefficient coefficient_read)
open SpreadRealTrace (reads compare)
open SpreadLevelScale (halfError)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def deviation_test (S : PTm 3) (M d y b : PTm n) :=
  let A := accuracy b
  let h := halfError b
  let C := gram (translate S M d zero y) M d
  positive (qsub (naturalPoint d) (energy (deviation C d (A*A) (h+h)) d d))

ipra_subst deviation_test [GaussianRationalNaturalScale.subst_naturalPoint,accuracy,halfError]

private theorem scalar (u D : PTm n) :
    Γ ⊢[PRAAx] reads (naturalPoint u) (ZT.ofNat (u*D)) D := by
  refine scalar_congr (.eqRefl _) ?_ (one_mul D)
    (scalar_rescale _ _ _ _ (natural_point_represents u).andE₁)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,re_scale,re_one,Q.mk_mul,map_mul,_root_.mul_one]

theorem clear (x a u D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] reads x (ZT.ofNat a) D)
    (bound : Γ ⊢[PRAAx] positive (qsub (naturalPoint u) x)) :
    Γ ⊢[PRAAx] le a (u*D) :=
  le_congr (add_zero _) (add_zero _) (compare _ _ _ _ _ hD (scalar _ _) h bound)

theorem identity_weight (C : Coordinates) (S : PTm 3) (G M d y R b : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (test : Γ ⊢[PRAAx] deviation_test S M d y b) :
    let A := accuracy b
    Γ ⊢[PRAAx] le (inst2 (coefficient C) zero y) (two*A*A*A*A*d*fourth R) := by
  unfold recorded at rows
  ipra_rcases rows as ⟨hg,hm,hw,hr,panel⟩
  have h0 : Γ ⊢[PRAAx] lt zero G := le_congr (.eqRefl _) hg (Common.one_le_succ _)
  have h₂ := Common.one_le_mul _ _ hr hr
  exact clear _ _ _ _ (Common.one_le_mul _ _ h₂ h₂)
    (coefficient_read C S G M d y R zero hg hm hw hr panel hd h0)
    (identity_bound (gram (translate S M d zero y) M d) _ _ hd hb test)

#print axioms identity_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung
