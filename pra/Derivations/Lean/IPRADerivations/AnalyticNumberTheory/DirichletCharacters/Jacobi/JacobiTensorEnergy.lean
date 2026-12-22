import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiTransformTensor
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiTransformEnergy

/-!
# One exact CRT energy step

After transforming the second CRT coordinate, apply the exact odd-prime
energy bound to each slice in the first coordinate. Finite Fubini exchanges
the remaining coordinate sums. The result pays only the prime used in this
step and leaves the sum of the cofactor energies of the original slices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTensorEnergy

open_ipra
open CrtResidueDecode (decode decodedBody decoded_body_at sum_decoded_grid)
open JacobiTransformData (transform coordinates slice projected projected_at)
open JacobiTransformTensor (transform_tensor)
open JacobiTransformEnergy (outputSquare subst_outputSquare outputBody output_body_at outputEnergy output_prime_le)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Analysis.PowerSums (sum_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev parameter (p N x : PTm n) := pairT (pairT p N) x
private abbrev primeArg : PTm 3 := fstT (fstT (var 2))
private abbrev cofactorArg : PTm 3 := sndT (fstT (var 2))
private abbrev dataArg : PTm 3 := sndT (var 2)

private def inputSquare (f : ZB) (a x : PTm n) : PTm n := zabs (f.val a x) * zabs (f.val a x)

@[simp] private theorem subst_inputSquare {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (a x : PTm n) :
    Syn.subst σ (inputSquare f a x) = inputSquare f (Syn.subst σ a) (Syn.subst σ x) := by
  simp only [inputSquare, zabs, ad, ZB.val, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, subst_inst2]

private abbrev inputBody (f : ZB) : PTm 2 :=
  zabs (⟨f.pos, f.neg⟩ : ZT 2) * zabs (⟨f.pos, f.neg⟩ : ZT 2)

private theorem input_body_at (f : ZB) (a x : PTm n) : inst2 (inputBody f) a x = inputSquare f a x := by
  simp only [inputBody, inputSquare, inst2, ZB.val, zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]

private def component (f : ZB) : PTm 3 :=
  inputSquare (projected f) (var 1) (coordinates primeArg cofactorArg (var 0) dataArg)

private def residual (f : ZB) : PTm 3 :=
  outputSquare (slice f) cofactorArg (var 0) (coordinates primeArg cofactorArg (var 1) dataArg)

/-- Energy in the remaining coordinate, as a body over the processed coordinate. -/
def residualRows (f : ZB) : PTm 2 := pB (residual f)

/-- The sum of complete cofactor energies for the slices in the prime coordinate. -/
def residualEnergy (f : ZB) (p N x : PTm n) : PTm n :=
  ap2 (sumF (residualRows f)) p (pairT N (parameter p N x))

@[simp] theorem subst_residualEnergy {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (p N x : PTm n) :
    Syn.subst σ (residualEnergy f p N x) = residualEnergy f (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [residualEnergy, subst_ap2, subst_pairT, parameter]

private theorem component_at (f : ZB) (p N a v x : PTm n) :
    Γ ⊢[PRAAx] inst3 (component f) v a (parameter p N x) ≐ inputSquare (projected f) a (coordinates p N v x) := by
  simp only [component, inst3, subst_inputSquare, coordinates, parameter, primeArg, cofactorArg, dataArg,
    subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (inputSquare (projected f) (var 0) (var 1) : PTm 2)
    with [.eqRefl a, congrPairT (congrPairT (ct_ff _ _ _) (ct_sf _ _ _)) (congrPairT (.eqRefl v) (snd_pair _ _))]
    using [subst_inputSquare]

private theorem residual_at (f : ZB) (p N a v x : PTm n) :
    Γ ⊢[PRAAx] inst3 (residual f) v a (parameter p N x) ≐ outputSquare (slice f) N v (coordinates p N a x) := by
  simp only [residual, inst3, subst_outputSquare, coordinates, parameter, primeArg, cofactorArg, dataArg,
    subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (outputSquare (slice f) (var 0) (var 1) (var 2) : PTm 3)
    with [ct_sf _ _ _, .eqRefl v,
      congrPairT (congrPairT (ct_ff _ _ _) (ct_sf _ _ _)) (congrPairT (.eqRefl a) (snd_pair _ _))]
    using [subst_outputSquare]

/-- Each processed coordinate contributes the energy of one slice of the original input. -/
theorem residual_row_at (f : ZB) (p N a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (residualRows f) a (pairT N (parameter p N x)) ≐
      outputEnergy (slice f) N (coordinates p N a x) := by
  refine (pB_at (residual f) a N (parameter p N x)).eqTrans
    (sum_congr_bounded (colB (residual f)) (outputBody (slice f)) (pairT a (parameter p N x))
      (pairT N (coordinates p N a x)) N ?_)
  ipra_enter [_hi] using [parameter, coordinates]
  rw [inst2_colB]
  exact (congrInst3 (residual f) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((residual_at f (Syn.shift p) (Syn.shift N) (Syn.shift a) (var 0) (Syn.shift x)).eqTrans
      (output_body_at (slice f) (Syn.shift N) (var 0) (coordinates (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift x))).eqSymm)

private theorem rows_compare (f : ZB) (p N a v x : PTm n) :
    Γ ⊢[PRAAx] inst3 (component f) v a (parameter p N x) ≐ inst3 (residual f) v a (parameter p N x) := by
  have projectedRead := projected_at (Γ := Γ) f p N a v x
  have read := zabs_congr (ZT.toZ_eq (congrAdd projectedRead.andE₁ projectedRead.andE₂.eqSymm))
  exact (component_at f p N a v x).eqTrans ((congrMul read read).eqTrans (residual_at f p N a v x).eqSymm)

private theorem complete_component_row (f : ZB) (p N v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (component f)) v (pairT p (parameter p N x)) ≐
      JacobiPrimeEnergy.inputEnergy (projected f) p (coordinates p N v x) := by
  refine (oB_at (component f) v p (parameter p N x)).eqTrans
    (sum_congr_bounded (rowB (component f)) (inputBody (projected f)) (pairT v (parameter p N x))
      (coordinates p N v x) p ?_)
  ipra_enter [_hi] using [parameter, coordinates]
  rw [inst2_rowB, input_body_at]
  exact (congrInst3 (component f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (component_at f (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift v) (Syn.shift x))

private theorem complete_residual_row (f : ZB) (p N v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (component f)) v (pairT p (parameter p N x)) ≐
      inst2 (oB (residual f)) v (pairT p (parameter p N x)) := by
  refine (oB_at (component f) v p (parameter p N x)).eqTrans ?_
  refine (sum_congr_bounded (rowB (component f)) (rowB (residual f)) (pairT v (parameter p N x))
    (pairT v (parameter p N x)) p ?_).eqTrans (oB_at (residual f) v p (parameter p N x)).eqSymm
  ipra_enter [_hi] using [parameter]
  rw [inst2_rowB, inst2_rowB]
  exact (congrInst3 (component f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((rows_compare f (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift v) (Syn.shift x)).eqTrans
      (congrInst3 (residual f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqSymm)

private abbrev original (f : ZB) : PTm 3 := decodedBody (outputBody f)
private abbrev originalParameter (p N x : PTm n) := parameter p N (pairT (p*N) x)

private theorem complete_original_row (f : ZB) (p N v x : PTm n) (posP : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd p N ≐ one) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] inst2 (oB (original f)) v (pairT p (originalParameter p N x)) ≐ outputEnergy (projected f) p (coordinates p N v x) := by
  refine (oB_at (original f) v p (originalParameter p N x)).eqTrans
    (sum_congr_bounded (rowB (original f)) (outputBody (projected f))
      (pairT v (originalParameter p N x)) (pairT p (coordinates p N v x)) p ?_)
  ipra_enter [hu] with [posP, hN, hv] using [originalParameter, parameter, coordinates]
  let P := Syn.shift p
  let Q := Syn.shift N
  let V := Syn.shift v
  let X := Syn.shift x
  let u : PTm (n+1) := var 0
  let Δ := lt u P :: Γ.map Fm.shift
  have unit : Δ ⊢[PRAAx] gcd P Q ≐ one :=
    (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop coprime).wk
  have read := zabs_congr (transform_tensor f P Q u V X posP hN unit hu hv)
  rw [inst2_rowB]
  exact (congrInst3 (original f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((decoded_body_at (outputBody f) P Q u V (pairT (P*Q) X)).eqTrans
      ((output_body_at f (P*Q) (decode P Q u V) X).eqTrans
        ((congrMul read read).eqTrans (output_body_at (projected f) P u (coordinates P Q V X)).eqSymm)))

private abbrev componentData (z : PTm n) :=
  pairT (fstT z) (pairT (fstT (sndT z)) (sndT (sndT (sndT z))))

private abbrev scaledComponent (f : ZB) : PTm 2 :=
  fstT (var 1) * inst2 (oB (component f)) (var 0) (componentData (var 1))

private theorem scaled_component_at (f : ZB) (p N v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledComponent f) v (pairT p (originalParameter p N x)) ≐
      p*inst2 (oB (component f)) v (pairT p (parameter p N x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![v, pairT p (originalParameter p N x)] (scaledComponent f) ≐ _
  simp only [scaledComponent, componentData, PTm.subst_mul, subst_fstT, subst_sndT, subst_pairT, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have context : Γ ⊢[PRAAx] componentData (pairT p (originalParameter p N x)) ≐ pairT p (parameter p N x) :=
    congrPairT (fst_pair _ _) (congrPairT (ct_fs _ _ _) ((congrSnd (ct_ss _ _ _)).eqTrans (snd_pair _ _)))
  exact congrMul (fst_pair _ _) (congrInst2 (oB (component f)) (.eqRefl v) context)

/-- The prime CRT coordinate costs at most the exact prime factor in square energy. -/
theorem one_prime_step (f : ZB) (p N x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd p N ≐ one) :
    Γ ⊢[PRAAx] le (outputEnergy f (p*N) x) (p*residualEnergy f p N x) := by
  let data := pairT p (parameter p N x)
  let source := pairT p (originalParameter p N x)
  have posP := Common.pos_of_two_le hp.andE₁
  have grid := sum_decoded_grid (outputBody f) p N (pairT (p*N) x) posP hN coprime
  have bound : Γ ⊢[PRAAx] le (ap2 (sumF (oB (original f))) N source) (ap2 (sumF (scaledComponent f)) N source) := by
    refine sum_le (oB (original f)) (scaledComponent f) source N ?_
    ipra_enter [hv] with [hp, odd, hN, posP] using [source, originalParameter, parameter, Fermat.subst_prime]
    let P := Syn.shift p
    let Q := Syn.shift N
    let X := Syn.shift x
    let v : PTm (n+1) := var 0
    let Δ := lt v Q :: Γ.map Fm.shift
    have unit : Δ ⊢[PRAAx] gcd P Q ≐ one :=
      (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop coprime).wk
    exact le_congr (complete_original_row f P Q v X posP hN unit hv).eqSymm
      ((congrMul (.eqRefl P) (complete_component_row f P Q v X).eqSymm).eqTrans
        (scaled_component_at f P Q v X).eqSymm)
      (output_prime_le (projected f) P (coordinates P Q v X) hp odd)
  have scalar := sum_scale_bounded (Γ := Γ) (scaledComponent f) (oB (component f)) N p data source (by
    ipra_enter [_hv] using [source, data, originalParameter, parameter]
    exact scaled_component_at f (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift x))
  have compare : Γ ⊢[PRAAx] ap2 (sumF (oB (component f))) N data ≐ ap2 (sumF (oB (residual f))) N data := by
    refine sum_congr_bounded _ _ data data N ?_
    ipra_enter [_hv] using [data, parameter]
    exact complete_residual_row f (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift x)
  exact le_congr grid.eqSymm
    (scalar.eqTrans (congrMul (.eqRefl p) (compare.eqTrans (fubini (residual f) N p (parameter p N x))))) bound

#print axioms one_prime_step
#print axioms residual_row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiTensorEnergy
