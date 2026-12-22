import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiTransformData
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiPrimeEnergy

/-!
# Energy of a literal Jacobi transform

The output norm is expressed using the individual transform terms. It
agrees with the signed row energy in the exact prime contraction, so that
CRT reindexing can act directly on its output coordinates.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformEnergy

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open JacobiTransformData (row row_at transform subst_transform transform_read)
open JacobiGramColumn (kernel character)
open FiniteGramEnergy (energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The square of the magnitude of one output term. -/
def outputSquare (f : ZB) (m u x : PTm n) : PTm n := zabs (transform f m u x) * zabs (transform f m u x)

@[simp] theorem subst_outputSquare {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (m u x : PTm n) :
    Syn.subst σ (outputSquare f m u x) = outputSquare f (Syn.subst σ m) (Syn.subst σ u) (Syn.subst σ x) := by
  simp only [outputSquare, PTm.subst_mul, LeanProofs.IPRA.Foundations.GapDecision.subst_zabs, subst_transform]

/-- The output-square body over the row index and the parameter `⟨m,x⟩`. -/
def outputBody (f : ZB) : PTm 2 := outputSquare f (fstT (var 1)) (var 0) (sndT (var 1))

theorem output_body_at (f : ZB) (m u x : PTm n) :
    Γ ⊢[PRAAx] inst2 (outputBody f) u (pairT m x) ≐ outputSquare f m u x := by
  simp only [inst2, outputBody, subst_outputSquare, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (outputSquare f (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _, .eqRefl u, snd_pair _ _] using [subst_outputSquare]

/-- The squared norm of the complete transform output. -/
def outputEnergy (f : ZB) (m x : PTm n) : PTm n := ap2 (sumF (outputBody f)) m (pairT m x)

@[simp] theorem subst_outputEnergy {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (m x : PTm n) :
    Syn.subst σ (outputEnergy f m x) = outputEnergy f (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [outputEnergy, subst_ap2, subst_pairT]

private abbrev convolutionRow (f : ZB) : ZT 2 := ⟨oB (kernel f).pos, oB (kernel f).neg⟩
private abbrev convolutionSquare (f : ZB) : PTm 2 := zabs (convolutionRow f) * zabs (convolutionRow f)

/-- The squared transform norm is the energy used in the exact finite Gram expansion. -/
theorem output_energy_read (f : ZB) (m x : PTm n) :
    Γ ⊢[PRAAx] outputEnergy f m x ≐ energy (kernel f) m m (pairT m x) := by
  refine sum_congr_bounded (outputBody f) (convolutionSquare f) (pairT m x) (pairT m (pairT m x)) m ?_
  ipra_enter [_hi]
  let M := Syn.shift m
  let X := Syn.shift x
  let u : PTm (n+1) := var 0
  let Δ := lt u M :: Γ.map Fm.shift
  have read := transform_read (Γ := Δ) f M u X
  have mk : ZT.toZ Δ ((kernel f).rows.val u (pairT M (pairT M X))) = ZT.toZ Δ (transform f M u X) :=
    ZT.toZ_eq (congrAdd read.andE₁ read.andE₂.eqSymm)
  have abs := zabs_congr mk
  have term : inst2 (convolutionSquare f) u (pairT M (pairT M X)) =
      zabs ((kernel f).rows.val u (pairT M (pairT M X))) * zabs ((kernel f).rows.val u (pairT M (pairT M X))) := by
    simp only [convolutionSquare, ZB3.rows, ZB.val, inst2,
      zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]
  change Δ ⊢[PRAAx] inst2 (outputBody f) u (pairT M X) ≐ inst2 (convolutionSquare f) u (pairT M (pairT M X))
  rw [term]
  exact (output_body_at f M u X).eqTrans (congrMul abs abs).eqSymm

/-- The exact odd-prime contraction in terms of the literal transform output norm. -/
theorem output_prime_le (f : ZB) (p x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] le (outputEnergy f p x) (p*JacobiPrimeEnergy.inputEnergy f p x) :=
  le_congr (output_energy_read f p x).eqSymm (.eqRefl _)
    (JacobiPrimeEnergy.energy_le f p p x hp odd (Common.pos_of_two_le hp.andE₁) (le_refl p))

private theorem transform_congr_input (f g : ZB) (m u x y : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    ZT.toZ Γ (transform f m u x) = ZT.toZ Γ (transform g m u y) := by
  refine ZB.toZ_sum_congr (row f) (row g) (pairT u (pairT m x)) (pairT u (pairT m y)) m ?_
  ipra_enter [hi]
  let i : PTm (n+1) := var 0
  let M := Syn.shift m
  let U := Syn.shift u
  let X := Syn.shift x
  let Y := Syn.shift y
  let Δ := lt i M :: Γ.map Fm.shift
  have same := ZT.toZ_eq (inputs.allOpen.wk.impE hi)
  apply ZT.derive
  change ZT.toZ Δ ((row f).val i (pairT U (pairT M X))) = ZT.toZ Δ ((row g).val i (pairT U (pairT M Y)))
  rw [row_at (Γ := Δ) f M U i X, row_at (Γ := Δ) g M U i Y, ZT.toZ_mul, ZT.toZ_mul]
  exact congrArg (ZT.toZ Δ (character M (U+i)) * ·) same

private theorem subst_shift_under_binder (t : PTm n) :
    Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.subst (fun i : Fin n => var i.succ) t) =
      Syn.shift (Syn.shift t) :=
  Syn.subst_up_shift (fun i : Fin n => (Syn.var i.succ : PTm (n + 1))) t

/-- Equal signed inputs on the complete interval have equal squared output norms. -/
theorem energy_congr_input (f g : ZB) (m x y : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] outputEnergy f m x ≐ outputEnergy g m y := by
  refine sum_congr_bounded (outputBody f) (outputBody g) (pairT m x) (pairT m y) m ?_
  ipra_enter [_hu] with [inputs] using [ZB.val, ZT.subst, subst_shift_under_binder]
  let u : PTm (n+1) := var 0
  let M := Syn.shift m
  let X := Syn.shift x
  let Y := Syn.shift y
  have same := zabs_congr (transform_congr_input f g M u X Y inputs)
  exact (output_body_at f M u X).eqTrans ((congrMul same same).eqTrans (output_body_at g M u Y).eqSymm)

#print axioms output_energy_read
#print axioms output_prime_le
#print axioms energy_congr_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTransformEnergy
