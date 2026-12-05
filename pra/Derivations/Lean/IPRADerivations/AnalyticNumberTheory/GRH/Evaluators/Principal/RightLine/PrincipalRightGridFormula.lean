import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRationalGrid

/-!
# Bounded object formula for the principal right-hand grid

The mesh dimensions, first active column and sampling precision are
primitive-recursive terms of the input. The two bounded quantifiers
range over every rational check of the original compiled Horner table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridFormula

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter StandardArithmetic Polynomial
open StandardGaussianFiniteFolds (eval_numeral)
open QuadraticRightBoxGrid (read_centeredVertex read_vertexGuard_iff)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open PrincipalRightBoxGrid (denominator first meshBase vertex)
open PrincipalRightRationalGrid (samplingPrecision vertexGuard GridCertified)
open PrincipalTaylorScheduledTable (read_scheduled_program)
open PrincipalTaylorComputedApproximation (computedApproximant)
open PrincipalApproximantBounds (derivativeCap)
open scoped Fm

variable {n : ℕ}

private def mesh (q H D : PTm n) : PTm n :=
  num 8*D*(num 262144*q*pw (H+num 14) two)

def denominatorT (q L H D : PTm n) : PTm n := mesh q H D*(num 16*L)

def firstT (q L H D : PTm n) : PTm n := mesh q H D*(num 8*L+one)

def samplingPrecisionT (D : PTm n) : PTm n := two+strictBinaryLength D

ipra_subst denominatorT [mesh,PTm.subst_num,pw,subst_ap2,two,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst firstT [mesh,PTm.subst_num,pw,subst_ap2,two,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

variable {Γ : List (Fm PTm n)}

/-- The literal mesh denominator grows by exactly the level multiplier. -/
theorem denominator_scale (q L H D m : PTm n) :
    Γ ⊢[PRAAx] denominatorT (q*m) L H D ≐ denominatorT q L H D*m := by
  unfold denominatorT mesh
  ipra_ring

/-- The first active column grows by exactly the same multiplier. -/
theorem first_scale (q L H D m : PTm n) :
    Γ ⊢[PRAAx] firstT (q*m) L H D ≐ firstT q L H D*m := by
  unfold firstT mesh
  ipra_ring

theorem denominator_positive (q L H D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (denominatorT q L H D) := by
  have hH : Γ ⊢[PRAAx] le one (H+num 14) :=
    le_trans (Common.one_le_succ (num 13)) (le_add_left (num 14) H)
  unfold denominatorT mesh
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hD)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 262143)) hq)
        (pw_one_le hH two)))
    (Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hL)

/-- Every active column lies in the left guard of the retained comparison. -/
theorem denominator_le_of_active (q L H D i : PTm n)
    (hi : Γ ⊢[PRAAx] le (firstT q L H D) i) : Γ ⊢[PRAAx] le (denominatorT q L H D) (two*i) := by
  have lower : Γ ⊢[PRAAx] le (denominatorT q L H D) (two*firstT q L H D) := by
    apply le_of_eq_add (d := two*mesh q H D)
    unfold denominatorT firstT
    ipra_ring
  exact le_trans lower (mul_le_mul_left two hi)

private theorem read_mesh (q H D : PTm n) (e : Fin n → ℕ) :
    termValue (mesh q H D) e = meshBase (termValue q e) (termValue H e) (termValue D e) := by
  unfold mesh meshBase derivativeCap
  simp only [eval_mul,eval_pw,eval_two,eval_add,eval_numeral]
  rfl

theorem read_denominatorT (q L H D : PTm n) (e : Fin n → ℕ) :
    termValue (denominatorT q L H D) e = denominator (termValue q e) (termValue L e)
      (termValue H e) (termValue D e) := by
  simp only [denominatorT,denominator,eval_mul,eval_numeral,read_mesh]

theorem read_firstT (q L H D : PTm n) (e : Fin n → ℕ) :
    termValue (firstT q L H D) e = first (termValue q e) (termValue L e) (termValue H e) (termValue D e) := by
  have hOne : termValue (one : PTm n) e = 1 := rfl
  simp only [firstT,first,eval_mul,eval_numeral,eval_add,read_mesh,hOne]

theorem read_samplingPrecisionT (D : PTm n) (e : Fin n → ℕ) :
    termValue (samplingPrecisionT D) e = samplingPrecision (termValue D e) := by
  simp only [samplingPrecisionT,samplingPrecision,eval_add,eval_two,read_strictBinaryLength]

theorem vertexGuard_iff (q J k D S H i j : PTm n) (e : Fin n → ℕ) (hD : 0 < termValue D e)
    (hS : 0 < termValue S e) : naturalTerms.Holds (vertexGuard q J k D S H i j) e ↔
      1/(termValue D e : ℝ) ≤ ‖(computedApproximant (termValue q e) (termValue J e)
        (termValue k e)).eval (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e))‖ := by
  rw [vertexGuard,read_vertexGuard_iff _ _ _ hD,
    read_scheduled_program,read_centeredVertex _ _ _ _ _ _ hS,sub_add_cancel]

/-- Hypotheses on a pair of in-range grid indices, then the indicated test. -/
def allActive (q L H D : PTm n) (body : Fm PTm (n+2)) : Fm PTm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶ lt (var 0) (up (succ (two*H*S))) ⟶
    le (up (firstT q L H D)) (var 1) ⟶ body))

/-- Every active pair of bounded mesh indices passes its rational guard. -/
def gridFormula (q J L H D : PTm n) : Fm PTm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  let I := firstT q L H D
  let k := samplingPrecisionT D
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶ lt (var 0) (up (succ (two*H*S))) ⟶
    le (up I) (var 1) ⟶ vertexGuard (up q) (up J) (up k) (up D) (up S) (up H) (var 1) (var 0)))

theorem first_index (e : Fin n → ℕ) (i j : ℕ) :
    termValue (var 1 : PTm (n+2)) (Fin.cases j (Fin.cases i e)) = i := rfl

theorem second_index (e : Fin n → ℕ) (i j : ℕ) :
    termValue (var 0 : PTm (n+2)) (Fin.cases j (Fin.cases i e)) = j := rfl

private theorem holds_all (A : Fm PTm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (.all A) e ↔ ∀ x, naturalTerms.Holds A (Fin.cases x e) := Iff.rfl

private theorem holds_imp (A B : Fm PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (A ⟶ B) e ↔ (naturalTerms.Holds A e → naturalTerms.Holds B e) := Iff.rfl

theorem holds_allActive (q L H D : PTm n) (body : Fm PTm (n+2)) (e : Fin n → ℕ) :
    let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
    naturalTerms.Holds (allActive q L H D body) e ↔ ∀ i j : ℕ,
      i < 4*S+1 → j < 2*termValue H e*S+1 →
      first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
      naturalTerms.Holds body (Fin.cases j (Fin.cases i e)) := by
  simp only [allActive,holds_all,holds_imp,holds_lt,holds_le,first_index,second_index,eval_shift,
    eval_succ,eval_mul,eval_numeral,eval_zero,Nat.zero_add,Nat.reduceAdd,read_denominatorT,read_firstT]

set_option maxRecDepth 1500 in
private theorem holds_vertex_margin (q J L H D : PTm n) (e : Fin n → ℕ)
    (hD : 0 < termValue D e)
    (hS : 0 < denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)) :
    let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
    let P := computedApproximant (termValue q e) (termValue J e) (samplingPrecision (termValue D e))
    naturalTerms.Holds (gridFormula q J L H D) e ↔
      ∀ i j : ℕ, i < 4*S+1 → j < 2*(termValue H e)*S+1 →
        first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
        1/(termValue D e : ℝ) ≤ ‖P.eval (vertex S (termValue H e) i j)‖ := by
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  let k := samplingPrecisionT D
  let G := vertexGuard (up q) (up J) (up k) (up D) (up S) (up H) (var 1) (var 0)
  let v : ℕ → ℕ → Fin (n+2) → ℕ := fun i j => Fin.cases j (Fin.cases i e)
  change naturalTerms.Holds (allActive q L H D G) e ↔ _
  refine (holds_allActive q L H D G e).trans ?_
  have hg (i j : ℕ) : naturalTerms.Holds G (v i j) ↔
      1/(termValue D e : ℝ) ≤ ‖(computedApproximant (termValue q e) (termValue J e)
        (samplingPrecision (termValue D e))).eval
          (vertex (denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e))
            (termValue H e) i j)‖ := by
    have hd : 0 < termValue (up D) (v i j) := by simpa only [v,up,eval_shift] using hD
    have hs : 0 < termValue (up S) (v i j) := by
      simpa only [v,up,S,eval_shift,read_denominatorT] using hS
    have he := vertexGuard_iff (up q) (up J) (up k) (up D) (up S) (up H) (var 1) (var 0) (v i j) hd hs
    simpa only [G,v,up,S,k,eval_shift,read_denominatorT,read_samplingPrecisionT,first_index,second_index] using he
  exact forall₂_congr fun i j => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => hg i j

/-- The exact finite certificate used by the principal contour is the
standard reading of a single bounded object formula. -/
theorem holds_gridFormula_iff (q J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    naturalTerms.Holds (gridFormula q J L H D) e ↔
      GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e) := by
  let Q := termValue q e
  let A := termValue J e
  let B := termValue L e
  let C := termValue H e
  let E := termValue D e
  let S := denominator Q B C E
  let K := samplingPrecision E
  let P := computedApproximant Q A K
  let e₀ : Fin 0 → ℕ := Fin.elim0
  have hS : 0 < S := by unfold S denominator meshBase derivativeCap Q B C E; positivity
  refine (holds_vertex_margin q J L H D e hD hS).trans ?_
  have he (i j : ℕ) : naturalTerms.Holds
      (vertexGuard (num Q) (num A) (num K) (num E) (num S) (num C) (num i) (num j)) e₀ ↔
        1/(E : ℝ) ≤ ‖P.eval (vertex S C i j)‖ := by
    have h := vertexGuard_iff (num Q) (num A) (num K) (num E) (num S) (num C) (num i) (num j) e₀
      (by rwa [eval_numeral]) (by rwa [eval_numeral])
    simpa only [eval_numeral,P] using h
  change (∀ i j : ℕ, i < 4*S+1 → j < 2*C*S+1 → first Q B C E ≤ i →
      1/(E : ℝ) ≤ ‖P.eval (vertex S C i j)‖) ↔ GridCertified Q A B C E
  constructor
  · intro h
    change ∀ i : Fin (4*S+1), ∀ j : Fin (2*C*S+1), first Q B C E ≤ i.val → _
    intro i j hi
    exact (he i.val j.val).2 (h i.val j.val i.isLt j.isLt hi)
  · intro h i j hi hj hf
    exact (he i j).1 (h ⟨i,hi⟩ ⟨j,hj⟩ hf)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridFormula
