import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiStageSlice
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiTensorEnergy

/-!
# Refining the exact squarefree Jacobi energy stage

Each remaining transform is attached to one processed CRT coordinate of
the fixed original input. Applying the odd-prime contraction to all such
slices pays the prime factor. Reassociating the input slices and reindexing
the two processed coordinates gives the energy at the next stage.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageEnergy

open_ipra
open JacobiTransformData (coordinates slice)
open JacobiTransformEnergy (outputEnergy subst_outputEnergy)
open JacobiTensorEnergy (residualRows residualEnergy residual_row_at one_prime_step)
open JacobiStageSlice (slice_assoc_energy)
open CrtResidueDecode (decode decodedBody decoded_body_at sum_decoded_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev rowParameter (H R x : PTm n) := pairT R (pairT (pairT H R) x)
private abbrev nestParameter (H p N x : PTm n) := pairT (pairT H p) (pairT N x)
private abbrev decodedParameter (H p N x : PTm n) := pairT (pairT H p) (rowParameter (H*p) N x)

private abbrev headArg : PTm 3 := fstT (fstT (var 2))
private abbrev primeArg : PTm 3 := sndT (fstT (var 2))
private abbrev tailArg : PTm 3 := fstT (sndT (var 2))
private abbrev dataArg : PTm 3 := sndT (sndT (var 2))

private def nestedEnergy (f : ZB) : PTm 3 :=
  outputEnergy (slice (slice f)) tailArg
    (coordinates primeArg tailArg (var 1) (coordinates headArg (primeArg*tailArg) (var 0) dataArg))

private theorem nested_at (f : ZB) (H p N a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (nestedEnergy f) a b (nestParameter H p N x) ≐
      outputEnergy (slice (slice f)) N (coordinates p N b (coordinates H (p*N) a x)) := by
  simp only [nestedEnergy, inst3, subst_outputEnergy, coordinates, nestParameter, headArg, primeArg, tailArg, dataArg,
    subst_pairT, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have headRead := ct_ff (Γ := Γ) H p (pairT N x)
  have primeRead := ct_sf (Γ := Γ) H p (pairT N x)
  have tailRead := ct_fs (Γ := Γ) (pairT H p) N x
  have xRead := ct_ss (Γ := Γ) (pairT H p) N x
  have first := congrPairT (congrPairT headRead (congrMul primeRead tailRead)) (congrPairT (.eqRefl a) xRead)
  have second := congrPairT (congrPairT primeRead tailRead) (congrPairT (.eqRefl b) first)
  ipra_congr (outputEnergy (slice (slice f)) (var 0) (var 1) : PTm 2)
    with [tailRead, second] using [subst_outputEnergy]

private theorem nested_row (f : ZB) (H p N a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (nestedEnergy f)) a (pairT p (nestParameter H p N x)) ≐
      residualEnergy (slice f) p N (coordinates H (p*N) a x) := by
  refine (oB_at (nestedEnergy f) a p (nestParameter H p N x)).eqTrans
    (sum_congr_bounded (rowB (nestedEnergy f)) (residualRows (slice f)) (pairT a (nestParameter H p N x))
      (rowParameter p N (coordinates H (p*N) a x)) p ?_)
  ipra_enter [_hb] using [nestParameter, rowParameter, coordinates]
  rw [inst2_rowB]
  exact (congrInst3 (nestedEnergy f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((nested_at f (Syn.shift H) (Syn.shift p) (Syn.shift N) (Syn.shift a) (var 0) (Syn.shift x)).eqTrans
      (residual_row_at (slice f) (Syn.shift p) (Syn.shift N) (var 0)
        (coordinates (Syn.shift H) (Syn.shift p*Syn.shift N) (Syn.shift a) (Syn.shift x))).eqSymm)

private theorem shifted_coprime {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift a) (Syn.shift b) ≐ one :=
  LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop h

private theorem reassociated_row (f : ZB) (H p N b x : PTm n)
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le two N)
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (old : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (new : Γ ⊢[PRAAx] gcd (H*p) N ≐ one) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] inst2 (pB (nestedEnergy f)) b (pairT H (nestParameter H p N x)) ≐
      inst2 (oB (decodedBody (residualRows f))) b (pairT H (decodedParameter H p N x)) := by
  refine (pB_at (nestedEnergy f) b H (nestParameter H p N x)).eqTrans ?_
  refine (sum_congr_bounded (colB (nestedEnergy f)) (rowB (decodedBody (residualRows f)))
    (pairT b (nestParameter H p N x)) (pairT b (decodedParameter H p N x)) H ?_).eqTrans
    (oB_at (decodedBody (residualRows f)) b H (decodedParameter H p N x)).eqSymm
  ipra_enter [ha] with [hH, hp, hN, hb] using [nestParameter, decodedParameter, rowParameter]
  let A := Syn.shift H
  let P := Syn.shift p
  let Q := Syn.shift N
  let B := Syn.shift b
  let X := Syn.shift x
  let a : PTm (n+1) := var 0
  let Δ := lt a A :: Γ.map Fm.shift
  have hpref' : Δ ⊢[PRAAx] gcd A P ≐ one := (shifted_coprime hpref).wk
  have hrem' : Δ ⊢[PRAAx] gcd P Q ≐ one := (shifted_coprime hrem).wk
  have old' : Δ ⊢[PRAAx] gcd A (P*Q) ≐ one := by
    simpa only [Δ, A, P, Q, a, Syn.shift, PTm.subst_mul] using (shifted_coprime old).wk (ψ := lt a A)
  have new' : Δ ⊢[PRAAx] gcd (A*P) Q ≐ one := by
    simpa only [Δ, A, P, Q, a, Syn.shift, PTm.subst_mul] using (shifted_coprime new).wk (ψ := lt a A)
  rw [inst2_colB, inst2_rowB]
  have before := (congrInst3 (Γ := Δ) (nestedEnergy f) (.eqRefl a)
      (fst_pair B (nestParameter A P Q X)) (snd_pair B (nestParameter A P Q X))).eqTrans
    (nested_at f A P Q a B X)
  have after := (congrInst3 (Γ := Δ) (decodedBody (residualRows f))
      (fst_pair B (decodedParameter A P Q X)) (.eqRefl a) (snd_pair B (decodedParameter A P Q X))).eqTrans
    ((decoded_body_at (residualRows f) A P a B (rowParameter (A*P) Q X)).eqTrans
      (residual_row_at f (A*P) Q (decode A P a B) X))
  exact before.eqTrans ((slice_assoc_energy f A P Q a B X hH hp hN hpref' hrem' old' new' ha hb).eqTrans after.eqSymm)

private theorem reassociate_sum (f : ZB) (H p N x : PTm n)
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le two N)
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (old : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (new : Γ ⊢[PRAAx] gcd (H*p) N ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (nestedEnergy f))) H (pairT p (nestParameter H p N x)) ≐ residualEnergy f (H*p) N x := by
  refine (fubini (nestedEnergy f) H p (nestParameter H p N x)).eqTrans ?_
  refine (sum_congr_bounded (pB (nestedEnergy f)) (oB (decodedBody (residualRows f))) (pairT H (nestParameter H p N x))
    (pairT H (decodedParameter H p N x)) p ?_).eqTrans
    (sum_decoded_grid (residualRows f) H p (rowParameter (H*p) N x) hH hp hpref).eqSymm
  ipra_enter [hb] with [hH, hp, hN] using [nestParameter, decodedParameter, rowParameter]
  let A := Syn.shift H
  let P := Syn.shift p
  let Q := Syn.shift N
  let B : PTm (n+1) := var 0
  let Δ := lt B P :: Γ.map Fm.shift
  have hpref' : Δ ⊢[PRAAx] gcd A P ≐ one := (shifted_coprime hpref).wk
  have hrem' : Δ ⊢[PRAAx] gcd P Q ≐ one := (shifted_coprime hrem).wk
  have old' : Δ ⊢[PRAAx] gcd A (P*Q) ≐ one := by
    simpa only [Δ, A, P, Q, B, Syn.shift, PTm.subst_mul] using (shifted_coprime old).wk (ψ := lt B P)
  have new' : Δ ⊢[PRAAx] gcd (A*P) Q ≐ one := by
    simpa only [Δ, A, P, Q, B, Syn.shift, PTm.subst_mul] using (shifted_coprime new).wk (ψ := lt B P)
  exact reassociated_row f A P Q B (Syn.shift x) hH hp hN hpref' hrem' old' new' hb

/-- The next prime moves to the processed product with the exact energy payment `p`. -/
theorem advance (f : ZB) (H p N x : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (odd : Γ ⊢[PRAAx] par p ≐ one) (hN : Γ ⊢[PRAAx] le two N)
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (old : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (new : Γ ⊢[PRAAx] gcd (H*p) N ≐ one) :
    Γ ⊢[PRAAx] le (residualEnergy f H (p*N) x) (p*residualEnergy f (H*p) N x) := by
  let input := rowParameter H (p*N) x
  let inner := pairT p (nestParameter H p N x)
  refine le_congr (.eqRefl _)
    (congrMul (.eqRefl p) (reassociate_sum f H p N x hH hp.andE₁ hN hpref hrem old new))
    (sum_le_scaled_sum (residualRows f) (oB (nestedEnergy f)) p H input inner ?_)
  ipra_enter [_ha] with [hp, odd, hN] using [input, inner, rowParameter, nestParameter, Fermat.subst_prime]
  let A := Syn.shift H
  let P := Syn.shift p
  let Q := Syn.shift N
  let X := Syn.shift x
  let a : PTm (n+1) := var 0
  let Δ := lt a A :: Γ.map Fm.shift
  have unit : Δ ⊢[PRAAx] gcd P Q ≐ one := (shifted_coprime hrem).wk
  exact le_congr (residual_row_at f A (P*Q) a X).eqSymm
    (congrMul (.eqRefl P) (nested_row f A P Q a X).eqSymm)
    (one_prime_step (slice f) P Q (coordinates A (P*Q) a X) hp odd hN unit)

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageEnergy
