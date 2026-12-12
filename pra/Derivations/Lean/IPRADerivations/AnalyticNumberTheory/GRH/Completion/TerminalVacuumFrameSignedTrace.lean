import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumZetaCoordinate
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! Compute the relative trace of the shifted frame power over one
common rational coefficient denominator using only signed sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameSignedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply represents subst_multiply subst_represents)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalRepresentations (represents_multiply)
open RationalSignedCommonDenominator (sum_normalize)
open TerminalVacuumRamanujanTrace (signed subst_signed)
open TerminalVacuumZetaCoordinate (exponent subst_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P k x : PTm n) := pairT (pairT P k) x

def integerWeight (P k i : PTm n) := signed P (exponent P k i)

def rationalWeight (P k i : PTm n) := normalize (integerWeight P k i) one

def rationalTerm (f : PTm 2) (P k i x : PTm n) :=
  multiply (inst2 f i x) (rationalWeight P k i)

def integerTerm (b : ZB) (P k i x : PTm n) :=
  b.val i x * integerWeight P k i

def rationalBody (f : PTm 2) : PTm 2 :=
  rationalTerm f (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))

def integerBody (b : ZB) : ZB :=
  let u := integerTerm b (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))
  ⟨u.pos,u.neg⟩

def traceNumerator (b : ZB) (P k N y : PTm n) := (integerBody b).sum N (data P k y)

ipra_subst data
ipra_subst integerWeight [subst_signed,subst_exponent]
ipra_subst rationalWeight [subst_integerWeight]
ipra_subst rationalTerm [subst_rationalWeight]

private theorem subst_val {m : ℕ} (σ : Fin n → PTm m) (b : ZB) (i x : PTm n) :
    ZT.subst σ (b.val i x) = b.val (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [ZB.val,ZT.subst,subst_inst2]

ipra_subst integerTerm [subst_val,subst_integerWeight,ZT.subst_mul]

theorem rational_at (f : PTm 2) (P k i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rationalBody f) i (data P k x) ≐ rationalTerm f P k i x := by
  ipra_eval [rationalBody,data,subst_rationalTerm]

private theorem subst_pos {m : ℕ} (σ : Fin n → PTm m) (b : ZB) (P k i x : PTm n) :
    Syn.subst σ (integerTerm b P k i x).pos =
      (integerTerm b (Syn.subst σ P) (Syn.subst σ k) (Syn.subst σ i) (Syn.subst σ x)).pos :=
  congrArg ZT.pos (subst_integerTerm σ b P k i x)

private theorem subst_neg {m : ℕ} (σ : Fin n → PTm m) (b : ZB) (P k i x : PTm n) :
    Syn.subst σ (integerTerm b P k i x).neg =
      (integerTerm b (Syn.subst σ P) (Syn.subst σ k) (Syn.subst σ i) (Syn.subst σ x)).neg :=
  congrArg ZT.neg (subst_integerTerm σ b P k i x)

theorem integer_at (b : ZB) (P k i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((integerBody b).val i (data P k x)) (integerTerm b P k i x) := by
  let z := data P k x
  let term : ZT 2 := integerTerm b (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))
  have head := fst_pair (Γ := Γ) (pairT P k) x
  have tail := snd_pair (Γ := Γ) (pairT P k) x
  have pos : Γ ⊢[PRAAx] ((integerBody b).val i z).pos ≐ (integerTerm b P k i x).pos := by
    change Γ ⊢[PRAAx] (ZT.subst ![i,z] term).pos ≐ _
    simp only [z,data,term,subst_integerTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr ((integerTerm b (var 0) (var 1) (var 2) (var 3)).pos : PTm 4)
      with [head.fstE,head.sndE,.eqRefl i,tail]
      using [subst_pos]
  have neg : Γ ⊢[PRAAx] ((integerBody b).val i z).neg ≐ (integerTerm b P k i x).neg := by
    change Γ ⊢[PRAAx] (ZT.subst ![i,z] term).neg ≐ _
    simp only [z,data,term,subst_integerTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr ((integerTerm b (var 0) (var 1) (var 2) (var 3)).neg : PTm 4)
      with [head.fstE,head.sndE,.eqRefl i,tail]
      using [subst_neg]
  exact congrAdd pos neg.eqSymm

/-- The signed Ramanujan shift contracts the whole prefix over the
same exact denominator as the input coefficients. -/
theorem trace_normalize (f : PTm 2) (b : ZB) (P k N x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (rationalBody f) N (data P k x) ≐
      normalize (traceNumerator b P k N y) D := by
  apply sum_normalize _ _ _ _ _ _ hD
  ipra_enter [hi] using [subst_data,subst_val,subst_represents]
  ipra_scope i sh Δ
  let P' := sh P
  let k' := sh k
  let D' := sh D
  let y' := sh y
  let x' := sh x
  have coeff : Δ ⊢[PRAAx] represents (inst2 f i x') (b.val i y') D' :=
    .impE rows.allOpen.wk hi
  have r := rational_at (Γ := Δ) f P' k' i x'
  have c := integer_at (Γ := Δ) b P' k' i y'
  have w := normalize_preserves_value (Γ := Δ) (integerWeight P' k' i) one (le_refl one)
  have product := represents_multiply _ _ _ _ D' one coeff w
  exact GaussianRationalHorner.scalar_congr r.eqSymm
    c.eqSymm (Common.mul_one_right _) product

#print axioms trace_normalize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameSignedTrace
