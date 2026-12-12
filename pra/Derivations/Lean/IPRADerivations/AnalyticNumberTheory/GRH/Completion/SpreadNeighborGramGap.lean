import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionDifference

/-! The two signs of the elementary Gram inequality.
Taking sums of |x−y|² and |x+y|² bounds both signs of a real
mixed entry without any square-root estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point point_sub point_zero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalNaturalScale (naturalPoint natural_point_add)
open SpreadProjectionPairing (gap subst_gap sum_gap square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def turn (neg : Bool) (q : PTm n) := if neg then qsub qzero q else q
def body (neg : Bool) (A : PTm 2) := turn neg A

@[simp] theorem subst_turn {m : ℕ} (neg : Bool) (q : PTm n) (σ : Fin n → PTm m) :
    Syn.subst σ (turn neg q) = turn neg (Syn.subst σ q) := by
  cases neg <;> simp [turn]

theorem body_at (neg : Bool) (A : PTm 2) (i x : PTm n) :
    inst2 (body neg A) i x = turn neg (inst2 A i x) := subst_turn neg _ _

theorem sum_at (neg : Bool) (A : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (body neg A) N x ≐ turn neg (sum A N x) := by
  cases neg
  · exact .eqRefl _
  · ipra_binduct_upto N using [subst_turn,subst_sum]
    · ipra_rw [GaussianRationalFiniteSum.sum_zero,GaussianRationalFiniteSum.sum_zero] using [subst_turn]
      simp only [turn,if_true]
      ipra_gauss_eq
    · ipra_step [ih,hj] using [subst_turn,subst_sum]
      ipra_rw [GaussianRationalFiniteSum.sum_succ,GaussianRationalFiniteSum.sum_succ,ih] using [subst_turn]
      rw [body_at]
      simp only [turn,if_true]
      ipra_gauss_eq

theorem gap_congr {a b c d x y z t : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y)
    (hc : Γ ⊢[PRAAx] c ≐ z) (hd : Γ ⊢[PRAAx] d ≐ t) :
    Γ ⊢[PRAAx] gap a b c d ≐ gap x y z t := by
  ipra_rw [ha,hb,hc,hd] using [subst_gap]

theorem turn_congr (neg : Bool) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] turn neg a ≐ turn neg b := by
  cases neg
  · exact e
  · simp only [turn,if_true]
    ipra_rw [e] using [subst_qsub]

theorem sub_congr {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (g : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] qsub a c ≐ qsub b d := by
  ipra_rw [h,g] using [subst_qsub]

private theorem right (a b : PTm n) :
    Γ ⊢[PRAAx] qmul a (qsub qzero b) ≐ qsub qzero (qmul a b) := by ipra_gauss_eq

private theorem left (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qzero a) b ≐ qsub qzero (qmul a b) := by ipra_gauss_eq

private theorem double (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qzero a) (qsub qzero b) ≐ qmul a b := by ipra_gauss_eq

theorem both (neg : Bool) (a b : PTm n) :
    Γ ⊢[PRAAx] positive (gap (qmul (point a) a) (turn neg (qmul (point a) b))
      (turn neg (qmul (point b) a)) (qmul (point b) b)) := by
  cases neg
  · exact square _ _
  · have e := (point_sub (Γ := Γ) qzero b).eqTrans (sub_congr point_zero (.eqRefl _))
    exact positive_congr (gap_congr (.eqRefl _) (right _ _)
      ((qmul_congr e (.eqRefl _)).eqTrans (left _ _))
      ((qmul_congr e (.eqRefl _)).eqTrans (double _ _))) (square a (qsub qzero b))

private theorem merge (t a b z : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qsub t a) (qsub t b)) (qsub (qadd a b) z) ≐ qsub (qadd t t) z := by
  ipra_gauss_eq

theorem cancel (a b x y C : PTm n)
    (h : Γ ⊢[PRAAx] positive (gap a x y b))
    (u : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) a))
    (v : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) b)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (C+C)) (qadd x y)) := by
  exact positive_congr ((merge _ _ _ _).eqTrans (sub_congr (natural_point_add _ _) (.eqRefl _)))
    (positive_add _ _ (positive_add _ _ u v) h)

#print axioms both
#print axioms sum_at
#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramGap
