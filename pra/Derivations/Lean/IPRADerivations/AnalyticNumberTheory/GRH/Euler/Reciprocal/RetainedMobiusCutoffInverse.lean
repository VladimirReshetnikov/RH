import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusCutoffInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! An inverse coefficient at one common sampler clock for every positive
index through a finite cutoff. The unit is the literal Gaussian one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusCutoffInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open GeneratedExponentTables (count subst_count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ChangedLevelPrimeFactor (sampleCost subst_sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_one_right)
open ReciprocalDivisorClock (indexed clock indexed_at subst_clock)
open RetainedMobiusReciprocal (row data row_at subst_data products_close)
open GaussianMobiusCutoffInverse (hyperbola paid)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def program : PTm 7 := clock (var 1) (succ (var 0)) (var 2) (var 3) (var 4) (var 5) (var 6)
private def args (p a b u v den : PTm n) := pack ![p,a,b,u,v,den]
ipra_subst args [subst_pack]

def rootClock (X floor p a b u v den : PTm n) : PTm n :=
  floor + ap2 (sumF (indexed program)) X (args p a b u v den)
ipra_subst rootClock [subst_args,subst_ap2,PTm.subst_add]

theorem pays_floor (X floor p a b u v den : PTm n) : Γ ⊢[PRAAx] le floor (rootClock X floor p a b u v den) :=
  le_add_right _ _

theorem pays_row (X floor p a b u v den i : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] le (clock p (succ i) a b u v den) (rootClock X floor p a b u v den) := by
  have atTerm := indexed_at (Γ := Γ) program i ![p,a,b,u,v,den]
  have fields : (Fin.cases i ![p,a,b,u,v,den] : Fin 7 → PTm n) = ![i,p,a,b,u,v,den] := by
    funext j; fin_cases j <;> rfl
  rw [fields] at atTerm
  have read : Γ ⊢[PRAAx] inst2 (indexed program) i (args p a b u v den) ≐ clock p (succ i) a b u v den := by
    simpa [args,program,subst_clock,Syn.subst_var] using atTerm
  exact le_trans (le_congr read (.eqRefl _) (sum_term_le (indexed program) (x := args p a b u v den) hi))
    (le_add_left _ floor)

private theorem all_paid (q o c X floor p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] paid row (data q o c K p a b u v den) X sampleCost (unit p) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,subst_rootClock,subst_sampleCost,subst_unit]
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
  have phase : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
    simpa only [sh,Syn.shift,subst_phasePrecisionFloor] using (Order.shift_le hc).wk
  exact products_close _ _ _ _ _ (succ i) _ _ _ _ _ (Order.shift_one_le hq).wk live (Common.one_le_succ _)
    (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk phase
    (pays_row (sh X) (sh floor) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i (Prf.hyp0 : Δ ⊢[PRAAx] _))

def cost (X : PTm n) := X*(succ X*sampleCost+succ X*sampleCost)
def precision (X : PTm n) := binaryLength (num 8*cost X)

/-- The signed hyperbolic products of the actual sampled character differ
by the literal unit up to an eighth, at any rational point and any
external clock requirement. -/
theorem inverse_unit (q o c X floor p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hX : Γ ⊢[PRAAx] le one X) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hp : Γ ⊢[PRAAx] le (precision X) p) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    let K := rootClock X floor p a b u v den
    let x := data q o c K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (hyperbola true row x (succ X) X)
      (qadd (hyperbola false row x (succ X) X) qone) one (num 8) := by
  let K := rootClock X floor p a b u v den
  let x := data q o c K p a b u v den
  have near := GaussianMobiusCutoffInverse.cutoff_inverse row x (succ X) X sampleCost (unit p)
    hX (le_refl _) (unit_positive p) (all_paid q o c X floor p a b u v den hq ho hc hb hd)
  have first := (row_at (Γ := Γ) q o c K p a b u v den one).eqTrans
    (ChangedLevelPrimeIdentity.prime_sample_one q o c K p a b u v den (Common.pos_of_one_le hq) ho)
  have value := (qmul_congr first (.eqRefl qone)).eqTrans (qmul_one_right qone qone_canonical)
  have actual := distance_congr (.eqRefl _) (qadd_congr (.eqRefl (hyperbola false row x (succ X) X)) value)
    (.eqRefl _) (.eqRefl _) near
  have cap : Γ ⊢[PRAAx] le (num 8*cost X) (unit p) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone hp)
  exact distance_radius_mono _ _ _ _ one (num 8) (unit_positive _) (Common.one_le_succ (num 7))
    (le_congr (mul_comm (num 8) (cost X)) (one_mul (unit p)).eqSymm cap) actual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusCutoffInverse
