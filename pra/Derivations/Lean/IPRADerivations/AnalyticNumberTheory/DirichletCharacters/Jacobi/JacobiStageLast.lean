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
open JacobiTransformData (coordinates slice slice_at)
open JacobiTransformEnergy (output_prime_le)
open JacobiTensorEnergy (residualEnergy residualRows residual_row_at)
open CrtResidueDecode (decode decodedBody decoded_body_at sum_decoded_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev parameter (H p x : PTm n) := pairT (pairT H p) x
private abbrev rowData (H p x : PTm n) := pairT p (parameter H p x)

private def slices (f : ZB) : PTm 3 :=
  inst2 (slice f).absSquare (var 1)
    (coordinates (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 0) (sndT (var 2)))

private theorem slices_at (f : ZB) (H p a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (slices f) a b (parameter H p x) ≐ inst2 (slice f).absSquare b (coordinates H p a x) := by
  simp only [slices, inst3, subst_inst2, coordinates, parameter, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact congrInst2 (slice f).absSquare (.eqRefl b)
    (congrPairT (congrPairT (ct_ff _ _ _) (ct_sf _ _ _)) (congrPairT (.eqRefl a) (snd_pair _ _)))

private theorem slice_norm (f : ZB) (H p a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (slices f)) a (rowData H p x) ≐ JacobiPrimeEnergy.inputEnergy (slice f) p (coordinates H p a x) := by
  refine (oB_at (slices f) a p (parameter H p x)).eqTrans
    (sum_congr_bounded (rowB (slices f)) (slice f).absSquare (pairT a (parameter H p x)) (coordinates H p a x) p ?_)
  ipra_enter [_hi] using [parameter, coordinates]
  rw [inst2_rowB]
  exact (congrInst3 (slices f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (slices_at f (Syn.shift H) (Syn.shift p) (Syn.shift a) (var 0) (Syn.shift x))

private theorem two_coordinates (f : ZB) (H p a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (slices f) a b (parameter H p x) ≐ inst3 (decodedBody f.absSquare) b a (parameter H p x) := by
  have s := slice_at (Γ := Γ) f H p a b x
  have value : ZT.toZ Γ ((slice f).val b (coordinates H p a x)) = ZT.toZ Γ (f.val (decode H p a b) x) :=
    ZT.toZ_eq (congrAdd s.andE₁ s.andE₂.eqSymm)
  have target := decoded_body_at (Γ := Γ) f.absSquare H p a b x
  rw [ZB.absSquare_at] at target
  exact (slices_at f H p a b x).eqTrans ((ZB.absSquare_of_toZ_eq value).eqTrans target.eqSymm)

private theorem reindex_norms (f : ZB) (H p x : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] le two p) (coprime : Γ ⊢[PRAAx] gcd H p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (slices f))) H (rowData H p x) ≐ JacobiPrimeEnergy.inputEnergy f (H*p) x := by
  refine (fubini (slices f) H p (parameter H p x)).eqTrans ?_
  refine (sum_congr_bounded (pB (slices f)) (oB (decodedBody f.absSquare))
    (pairT H (parameter H p x)) (pairT H (parameter H p x)) p ?_).eqTrans
    (sum_decoded_grid f.absSquare H p x hH hp coprime).eqSymm
  ipra_enter [_hb] using [parameter]
  let b : PTm (n+1) := var 0
  let A := Syn.shift H
  let P := Syn.shift p
  let X := Syn.shift x
  refine (pB_at (slices f) b A (parameter A P X)).eqTrans ?_
  refine (sum_congr_bounded (colB (slices f)) (rowB (decodedBody f.absSquare))
    (pairT b (parameter A P X)) (pairT b (parameter A P X)) A ?_).eqTrans
    (oB_at (decodedBody f.absSquare) b A (parameter A P X)).eqSymm
  ipra_enter [_ha] using [parameter]
  rw [inst2_colB, inst2_rowB]
  exact (congrInst3 (slices f) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((two_coordinates f (Syn.shift A) (Syn.shift P) (var 0) (Syn.shift b) (Syn.shift X)).eqTrans
      (congrInst3 (decodedBody f.absSquare) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqSymm)

/-- At the last prime the residual energy is at most that prime times the original input norm. -/
theorem last_prime (f : ZB) (H p x : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (odd : Γ ⊢[PRAAx] par p ≐ one) (coprime : Γ ⊢[PRAAx] gcd H p ≐ one) :
    Γ ⊢[PRAAx] le (residualEnergy f H p x) (p*JacobiPrimeEnergy.inputEnergy f (H*p) x) := by
  let data := rowData H p x
  refine le_congr (.eqRefl _) (congrMul (.eqRefl p) (reindex_norms f H p x hH hp.andE₁ coprime))
    (sum_le_scaled_sum (residualRows f) (oB (slices f)) p H data data ?_)
  ipra_enter [_ha] with [hp, odd] using [data, rowData, parameter, Fermat.subst_prime]
  let P := Syn.shift p
  let A := Syn.shift H
  let X := Syn.shift x
  let a : PTm (n+1) := var 0
  exact le_congr (residual_row_at f A P a X).eqSymm
    (congrMul (.eqRefl P) (slice_norm f A P a X).eqSymm)
    (output_prime_le (slice f) P (coordinates A P a X) hp odd)

#print axioms last_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageLast
