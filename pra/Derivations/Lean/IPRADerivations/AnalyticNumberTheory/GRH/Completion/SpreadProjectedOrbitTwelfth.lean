import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitRaw

/-! Clear the source height in the classical second moment. If A = 8b², the hypothesis is b¹² times the sum of the raw squared discrepancies at height A² bounded by A⁴ times the subgroup cardinality and source dimension. For b at least nine this even pays the undivided unit allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open SpreadGramError (natural_order)
open SpreadMatrixCompression (energy subst_energy)
open SpreadLevelScale (halfError)
open SpreadRamifiedBudget (accuracy)
open SpreadLinkYoung (deviation_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sixth (b : PTm n) := b*b*b*b*b*b
ipra_subst sixth

theorem height_le_sixth (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 9) b) :
    Γ ⊢[PRAAx] le (accuracy b * accuracy b) (sixth b) := by
  have d : Γ ⊢[PRAAx] le (num 64) (b*b) := by ipra_le sl (Common.mul_le_mul hb hb) + 17
  unfold accuracy sixth
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (b*b*b*b) d)

private theorem increase (u v x : PTm n) (a : Γ ⊢[PRAAx] le u v)
    (c : Γ ⊢[PRAAx] positive (qsub (naturalPoint u) x)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint v) x) := by
  refine positive_congr ?_ (positive_add _ _ (natural_order _ _ a) c)
  ipra_gauss_eq

def moment (A U : PTm 2) (J L d b a z : PTm n) :=
  let B := accuracy b * accuracy b
  let X := remainders A U (J+L) d B one a z
  positive (qsub (naturalPoint (B*B*(J*d)))
    (qmul (naturalPoint (sixth b*sixth b)) (energy X (J+L) (d*d))))
ipra_subst moment [accuracy,GaussianRationalHorner.subst_qmul]

theorem region_of_moment (A U : PTm 2) (J L d b a z : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (h : Γ ⊢[PRAAx] moment A U J L d b a z) :
    Γ ⊢[PRAAx] region A U J L d (accuracy b*accuracy b) (halfError b+halfError b) a z := by
  have e := height_le_sixth b hb
  have m := increase _ _ _ (mul_le_mul_right (J*d) (Common.mul_le_mul e e)) h
  have p : Γ ⊢[PRAAx] le one b := by ipra_le sl hb + 8
  have q := Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 8)) p) p
  have u := cancel_price _ _ _ (le_trans (Common.one_le_mul _ _ q q) e) m
  have hh := (SpreadLevelScale.reserve b (by ipra_le sl hb + 3)).andE₁
  have ht : Γ ⊢[PRAAx] le one (halfError b+halfError b) := le_trans hh (le_add_right _ _)
  refine region_of_raw _ _ _ _ _ _ _ _ _ ht (increase (J*d) _ _ ?_ u)
  exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (J*d) (Common.one_le_mul _ _ ht ht))

#print axioms height_le_sixth
#print axioms region_of_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
