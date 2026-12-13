import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVector

/-! Require local coefficients and a single vector equation for
the actual charged action. Each exceptional prime may supply its
own coefficients. No coefficient search appears in the pivot
program. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SpreadMatrixTrace (flip pre post)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeCyclic (vectorEquation subst_vectorEquation vector_monic)
open TerminalLatticeBlocks (satisfiesMonic subst_satisfiesMonic adjusted_central ascending subst_ascending)
open TerminalLatticePolynomial (central subst_central)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorWitness (p A m : PTm n) :=
  Fm.ex (coefficients (Syn.shift p) scalarOne (var 0) (Syn.shift m) ⋏
    vectorEquation (var 0) (lift (Syn.shift A) (Syn.shift m)) (Syn.shift m))

ipra_subst vectorWitness [Syn.subst_shift,Syn.shift_subst]

theorem vector_witness (p A m C : PTm n)
    (c : Γ ⊢[PRAAx] coefficients p scalarOne C m)
    (e : Γ ⊢[PRAAx] vectorEquation C (lift A m) m) :
    Γ ⊢[PRAAx] vectorWitness p A m := by
  refine .exI C ?_
  simpa only [Fm.subst_and,subst_coefficients,subst_vectorEquation,subst_lift,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,RationalGaussianEmbedding.subst_scalarOne] using c.andI e

theorem vector_relation (p P A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (k : Γ ⊢[PRAAx] central (TerminalLatticeCyclic.op P m) (lift A m) m)
    (v : Γ ⊢[PRAAx] vectorWitness p A m) :
    Γ ⊢[PRAAx] satisfiesMonic p A m := by
  unfold vectorWitness at v
  ipra_obtain q := v with [hp,hm,k] using [Fermat.subst_prime,subst_central,subst_lift,
    TerminalLatticeCyclic.subst_op,subst_satisfiesMonic]
  exact vector_monic _ _ _ _ _ hp hm k q.andE₁ q.andE₂

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1)

theorem charged_central (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] central (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x))
      (lift (chargedAction s τ h r a p x) (scalarAt a.degree x)) (scalarAt a.degree x) := by
  have e := charged_matrix s τ h r a p x hm
  exact SpreadMatrixTrace.chain (pre _ _ (flip e))
    (SpreadMatrixTrace.chain (adjusted_central _ _ _ _ _ _ _ _) (post _ _ e))

theorem charged_vector (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (v : Γ ⊢[PRAAx] vectorWitness p (chargedAction s τ h r a p x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] satisfiesMonic p (chargedAction s τ h r a p x) (scalarAt a.degree x) :=
  vector_relation p (ascending (scalarAt a.modulus x) (scalarAt a.degree x)) _ _ hp hm
    (charged_central s τ h r a p x hm) v

#print axioms vector_witness
#print axioms vector_relation
#print axioms charged_central
#print axioms charged_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
