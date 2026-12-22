import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiStageEnergy
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiStageLast
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorTraceSplit
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSquarefreePeel

/-!
# Exact energy contraction for an odd squarefree Jacobi transform

Keep the original signed input fixed during the least-prime trace. At
stage `(H,R)` the energy is the sum of the remaining transforms on each
processed CRT slice, multiplied by `H`. This quantity is nondecreasing
under the exact prime contraction. The terminal quantity is the original
modulus times the squared input norm.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiSquarefreeEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorTrace (trT trF tr_zero tr_succ trace_end step_big step_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (sqB)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf)
open JacobiSquarefreePeel (squarefree cofactor peel coprime_of_product)
open JacobiStageTrace (processed stage_factors tail_pos processed_pos processed_zero processed_step)
open JacobiStageEndpoints (stage_initial stage_terminal)
open JacobiTensorEnergy (residualEnergy subst_residualEnergy)
open JacobiTransformEnergy (outputEnergy subst_outputEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem congr_residual (f : ZB) {H H' R R' : PTm n} (x : PTm n)
    (head : Γ ⊢[PRAAx] H ≐ H') (tail : Γ ⊢[PRAAx] R ≐ R') :
    Γ ⊢[PRAAx] residualEnergy f H R x ≐ residualEnergy f H' R' x := by
  ipra_congr (residualEnergy f (var 0) (var 1) (var 2) : PTm 3)
    with [head, tail, .eqRefl x] using [subst_residualEnergy]

private theorem congr_inputEnergy (f : ZB) {m m' : PTm n} (x : PTm n) (same : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] JacobiPrimeEnergy.inputEnergy f m x ≐ JacobiPrimeEnergy.inputEnergy f m' x := by
  unfold JacobiPrimeEnergy.inputEnergy
  exact congrAp2 _ same (.eqRefl x)

private theorem advance_or_last (f : ZB) (H p N x : PTm n)
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (old : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (new : Γ ⊢[PRAAx] gcd (H*p) N ≐ one) :
    Γ ⊢[PRAAx] le (residualEnergy f H (p*N) x) (p*residualEnergy f (H*p) N x) := by
  refine .orE (lt_or_le one N) ?_ ?_
  · ipra_branch active with [hH, hp, odd, hpref, hrem, old, new]
    exact JacobiStageEnergy.advance f H p N x hH hp odd active hpref hrem old new
  · ipra_branch last with [hH, hp, odd, hN, hpref]
    have tail := le_antisymm last (Common.one_le_of_pos hN)
    have size := (congrMul (.eqRefl p) tail).eqTrans (Common.mul_one_right p)
    have left := congr_residual f x (.eqRefl H) size
    have right := (stage_terminal f (H*p) x).eqSymm.eqTrans (congr_residual f x (.eqRefl (H*p)) tail.eqSymm)
    exact le_congr left.eqSymm (congrMul (.eqRefl p) right) (JacobiStageLast.last_prime f H p x hH hp odd hpref)

private def measure (f : ZB) (i M x : PTm n) : PTm n :=
  processed i M * residualEnergy f (processed i M) (trT i M) x

private def invariant (f : ZB) (i M x : PTm n) : Fm PTm n :=
  (par (trT i M) ≐ one) ⋏ (squarefree (trT i M) ⋏ le (outputEnergy f M x) (measure f i M x))

@[simp] private theorem subst_measure {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (i M x : PTm n) :
    Syn.subst σ (measure f i M x) = measure f (Syn.subst σ i) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [measure, processed, trT, quo, PTm.subst_mul, subst_ap2, subst_residualEnergy]

@[simp] private theorem subst_invariant {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (i M x : PTm n) :
    (invariant f i M x).subst σ = invariant f (Syn.subst σ i) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [invariant, squarefree, trT, par, one, Fm.subst_and, Fm.subst_eq, subst_le, subst_ap1, subst_ap2,
    PTm.subst_succ, PTm.subst_zero, subst_measure, subst_outputEnergy]

private theorem invariant_start (f : ZB) (M x : PTm n) (hM : Γ ⊢[PRAAx] le two M)
    (odd : Γ ⊢[PRAAx] par M ≐ one) (free : Γ ⊢[PRAAx] squarefree M) :
    Γ ⊢[PRAAx] invariant f zero M x := by
  have tail := tr_zero (Γ := Γ) M
  have head := processed_zero M (Common.pos_of_two_le hM)
  have first := (congrAp1 parF tail).eqTrans odd
  have second := (congrAp2 (sumF sqB) (congrSucc tail) tail).eqTrans free
  have read : Γ ⊢[PRAAx] measure f zero M x ≐ outputEnergy f M x :=
    (congrMul head (congr_residual f x head tail)).eqTrans
      ((one_mul _).eqTrans (stage_initial f M x hM))
  exact .andI first (.andI second (le_congr (.eqRefl _) read.eqSymm (le_refl _)))

private theorem invariant_step (f : ZB) (i M x : PTm n) (posM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (freeM : Γ ⊢[PRAAx] squarefree M) (prior : Γ ⊢[PRAAx] invariant f i M x) :
    Γ ⊢[PRAAx] invariant f (succ i) M x := by
  let H := processed i M
  let R := trT i M
  have posH := processed_pos i M posM
  have posR := tail_pos i M posM
  refine .orE (lt_or_le one R) ?_ ?_
  · ipra_branch active with [prior, posM, freeM, posH, posR]
    let p := lpf R
    let N := cofactor R
    have fields := peel R active prior.andE₁ prior.andE₂.andE₁
    have tail : _ ⊢[PRAAx] trT (succ i) M ≐ N := (tr_succ i M).eqTrans (step_big active).andE₁
    have head : _ ⊢[PRAAx] processed (succ i) M ≐ H*p := processed_step i M posM active
    have oldFactor := (stage_factors i M posM).eqTrans (congrMul (.eqRefl H) fields.factor)
    have newFactor := oldFactor.eqTrans (mul_assoc H p N).eqSymm
    have posP := Common.pos_of_two_le fields.prime.andE₁
    have posPN := LeanProofs.IPRA.Combinatorics.Binomial.pos_mul posP fields.cofactorPositive
    have posHP := LeanProofs.IPRA.Combinatorics.Binomial.pos_mul posH posP
    have old := coprime_of_product M H (p*N) posM posH posPN oldFactor freeM
    have new := coprime_of_product M (H*p) N posM posHP fields.cofactorPositive newFactor freeM
    have coprimePrefix := LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative.cop_left posP old
    have paid := advance_or_last f H p N x posH fields.prime fields.primeOdd fields.cofactorPositive
      coprimePrefix fields.coprime old new
    have comparison := mul_le_mul_left H paid
    have nextBound := le_congr (congrMul (.eqRefl H) (congr_residual f x (.eqRefl H) fields.factor.eqSymm))
      ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul head (congr_residual f x head tail)).eqSymm) comparison
    have nextOdd := (congrAp1 parF tail).eqTrans fields.cofactorOdd
    have nextFree := (congrAp2 (sumF sqB) (congrSucc tail) tail).eqTrans fields.cofactorSquarefree
    exact .andI nextOdd (.andI nextFree (le_trans prior.andE₂.andE₂ nextBound))
  · ipra_branch inactive with [prior, posR]
    have tailOne := le_antisymm inactive (Common.one_le_of_pos posR)
    have tail := ((tr_succ i M).eqTrans (step_small inactive)).eqTrans tailOne.eqSymm
    have head := congrAp2 quoF (.eqRefl M) tail
    exact .andI ((congrAp1 parF tail).eqTrans prior.andE₁)
      (.andI ((congrAp2 (sumF sqB) (congrSucc tail) tail).eqTrans prior.andE₂.andE₁)
        (le_congr (.eqRefl _) (congrMul head (congr_residual f x head tail)).eqSymm prior.andE₂.andE₂))

/-- Exact contraction by the modulus for every signed input and odd squarefree modulus greater than one. -/
theorem squarefree_energy_le (f : ZB) (M x : PTm n) (hM : Γ ⊢[PRAAx] le two M)
    (odd : Γ ⊢[PRAAx] par M ≐ one) (free : Γ ⊢[PRAAx] squarefree M) :
    Γ ⊢[PRAAx] le (outputEnergy f M x) (M*JacobiPrimeEnergy.inputEnergy f M x) := by
  have posM := Common.pos_of_two_le hM
  have finish : Γ ⊢[PRAAx] invariant f M M x := by
    ipra_qfind_at M with (invariant f (var 0) (Syn.shift M) (Syn.shift x))
      (by unfold invariant; exact ⟨trivial, trivial, le_QF _ _⟩) [subst_invariant]
    · exact invariant_start f M x hM odd free
    · let Δ := invariant f (var 0) (Syn.shift M) (Syn.shift x) :: Γ.map Fm.shift
      have free' : Δ ⊢[PRAAx] squarefree (Syn.shift M) := by
        have shifted := free.shift
        simpa only [Δ, Fm.shift, Syn.shift, squarefree, AnalyticNumberTheory.Mobius.sq, Fm.subst_eq,
          PTm.subst_succ, PTm.subst_zero, subst_ap2] using shifted.wk
      exact invariant_step f (var 0) (Syn.shift M) (Syn.shift x) (Common.pos_shift posM).wk free' Prf.hyp0
  have tail := trace_end (Γ := Γ) posM
  have head := (congrAp2 quoF (.eqRefl M) tail).eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection.quo_one M)
  have read : Γ ⊢[PRAAx] measure f M M x ≐ M*JacobiPrimeEnergy.inputEnergy f M x :=
    (congrMul head (congr_residual f x head tail)).eqTrans (congrMul (.eqRefl M) (stage_terminal f M x))
  exact le_congr (.eqRefl _) read finish.andE₂.andE₂

#print axioms squarefree_energy_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiSquarefreeEnergy
