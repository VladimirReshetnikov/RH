import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiStageEndpoints

/-!
# The last odd-prime payment in the Jacobi energy stages

When the remaining product is prime, apply the prime contraction on every
processed CRT slice. The sum of their input norms reindexes to the original
input norm, with no extra factor.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageLast

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Analysis.PowerSums (sum_le)
open JacobiTransformData (coordinates slice slice_at)
open JacobiTransformEnergy (output_prime_le)
open JacobiTensorEnergy (residualEnergy residualRows residual_row_at)
open CrtResidueDecode (decode decodedBody decoded_body_at sum_decoded_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inputSquare (f : ZB) (i x : PTm n) : PTm n := zabs (f.val i x)*zabs (f.val i x)

@[simp] private theorem subst_inputSquare {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (i x : PTm n) :
    Syn.subst σ (inputSquare f i x) = inputSquare f (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [inputSquare, ZB.val, zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, subst_inst2]

private abbrev inputBody (f : ZB) : PTm 2 := zabs (⟨f.pos, f.neg⟩ : ZT 2)*zabs (⟨f.pos, f.neg⟩ : ZT 2)

private theorem input_body_at (f : ZB) (i x : PTm n) : inst2 (inputBody f) i x = inputSquare f i x := by
  simp only [inputSquare, inputBody, ZB.val, inst2, zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]

private abbrev parameter (H p x : PTm n) := pairT (pairT H p) x
private abbrev rowData (H p x : PTm n) := pairT p (parameter H p x)

private def slices (f : ZB) : PTm 3 :=
  inputSquare (slice f) (var 1) (coordinates (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 0) (sndT (var 2)))

private theorem slices_at (f : ZB) (H p a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (slices f) a b (parameter H p x) ≐ inputSquare (slice f) b (coordinates H p a x) := by
  simp only [slices, inst3, subst_inputSquare, coordinates, parameter, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (inputSquare (slice f) (var 0) (var 1) : PTm 2)
    with [.eqRefl b, congrPairT (congrPairT (ct_ff _ _ _) (ct_sf _ _ _)) (congrPairT (.eqRefl a) (snd_pair _ _))]
    using [subst_inputSquare]

private theorem slice_norm (f : ZB) (H p a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (slices f)) a (rowData H p x) ≐ JacobiPrimeEnergy.inputEnergy (slice f) p (coordinates H p a x) := by
  refine (oB_at (slices f) a p (parameter H p x)).eqTrans
    (sum_congr_bounded (rowB (slices f)) (inputBody (slice f)) (pairT a (parameter H p x)) (coordinates H p a x) p ?_)
  ipra_enter [_hi] using [parameter, coordinates]
  rw [inst2_rowB, input_body_at]
  exact (congrInst3 (slices f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (slices_at f (Syn.shift H) (Syn.shift p) (Syn.shift a) (var 0) (Syn.shift x))

private theorem two_coordinates (f : ZB) (H p a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (slices f) a b (parameter H p x) ≐ inst3 (decodedBody (inputBody f)) b a (parameter H p x) := by
  have s := slice_at (Γ := Γ) f H p a b x
  have value : ZT.toZ Γ ((slice f).val b (coordinates H p a x)) = ZT.toZ Γ (f.val (decode H p a b) x) :=
    ZT.toZ_eq (congrAdd s.andE₁ s.andE₂.eqSymm)
  have abs := zabs_congr value
  have target := decoded_body_at (Γ := Γ) (inputBody f) H p a b x
  rw [input_body_at] at target
  exact (slices_at f H p a b x).eqTrans ((congrMul abs abs).eqTrans target.eqSymm)

private theorem reindex_norms (f : ZB) (H p x : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] le two p) (coprime : Γ ⊢[PRAAx] gcd H p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (slices f))) H (rowData H p x) ≐ JacobiPrimeEnergy.inputEnergy f (H*p) x := by
  refine (fubini (slices f) H p (parameter H p x)).eqTrans ?_
  refine (sum_congr_bounded (pB (slices f)) (oB (decodedBody (inputBody f)))
    (pairT H (parameter H p x)) (pairT H (parameter H p x)) p ?_).eqTrans
    (sum_decoded_grid (inputBody f) H p x hH hp coprime).eqSymm
  ipra_enter [_hb] using [parameter]
  let b : PTm (n+1) := var 0
  let A := Syn.shift H
  let P := Syn.shift p
  let X := Syn.shift x
  refine (pB_at (slices f) b A (parameter A P X)).eqTrans ?_
  refine (sum_congr_bounded (colB (slices f)) (rowB (decodedBody (inputBody f)))
    (pairT b (parameter A P X)) (pairT b (parameter A P X)) A ?_).eqTrans
    (oB_at (decodedBody (inputBody f)) b A (parameter A P X)).eqSymm
  ipra_enter [_ha] using [parameter]
  rw [inst2_colB, inst2_rowB]
  exact (congrInst3 (slices f) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((two_coordinates f (Syn.shift A) (Syn.shift P) (var 0) (Syn.shift b) (Syn.shift X)).eqTrans
      (congrInst3 (decodedBody (inputBody f)) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqSymm)

private abbrev cost (f : ZB) : PTm 2 := fstT (var 1)*inst2 (oB (slices f)) (var 0) (var 1)

private theorem cost_at (f : ZB) (H p a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cost f) a (rowData H p x) ≐ p*inst2 (oB (slices f)) a (rowData H p x) := by
  change Γ ⊢[PRAAx] Syn.subst ![a, rowData H p x] (cost f) ≐ _
  simp only [cost, subst_inst2, PTm.subst_mul, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (.eqRefl _)

/-- At the last prime the residual energy is at most that prime times the original input norm. -/
theorem last_prime (f : ZB) (H p x : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (odd : Γ ⊢[PRAAx] par p ≐ one) (coprime : Γ ⊢[PRAAx] gcd H p ≐ one) :
    Γ ⊢[PRAAx] le (residualEnergy f H p x) (p*JacobiPrimeEnergy.inputEnergy f (H*p) x) := by
  let data := rowData H p x
  have bound : Γ ⊢[PRAAx] le (residualEnergy f H p x) (ap2 (sumF (cost f)) H data) := by
    refine sum_le (residualRows f) (cost f) data H ?_
    ipra_enter [_ha] with [hp, odd] using [data, rowData, parameter, Fermat.subst_prime]
    let P := Syn.shift p
    let A := Syn.shift H
    let X := Syn.shift x
    let a : PTm (n+1) := var 0
    exact le_congr (residual_row_at f A P a X).eqSymm ((congrMul (.eqRefl P) (slice_norm f A P a X).eqSymm).eqTrans
      (cost_at f A P a X).eqSymm) (output_prime_le (slice f) P (coordinates A P a X) hp odd)
  have scalar := sum_scale_bounded (Γ := Γ) (cost f) (oB (slices f)) H p data data (by
    ipra_enter [_ha] using [data, rowData, parameter]
    exact cost_at f (Syn.shift H) (Syn.shift p) (var 0) (Syn.shift x))
  exact le_congr (.eqRefl _) (scalar.eqTrans (congrMul (.eqRefl p) (reindex_norms f H p x hH hp.andE₁ coprime))) bound

#print axioms last_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageLast
