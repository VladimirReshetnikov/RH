import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadFixerGram

/-! # A coset restriction as a second Gram factor -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict restrict_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram
  (basis coset_dot labels subst_labels cosets subst_cosets)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p f c : PTm 2} {G J u v i j : PTm n}

theorem coset_at (w : PTm 2) (y : PTm n)
    (h : Γ ⊢[PRAAx] cosets p f c G J u v)
    (hi : Γ ⊢[PRAAx] lt i G) (hj : Γ ⊢[PRAAx] lt j G) :
    Γ ⊢[PRAAx] factorAt (relative p (restrict w f)) (relative p w) (basis c)
      J (pairT u (pairT y v)) (pairT u y) v i j := by
  have row : Γ ⊢[PRAAx] labels p f c G J i u v := by
    ipra_elim h at i with [hi] using [cosets,subst_labels]
  have e : Γ ⊢[PRAAx] eqb (inst2 c j v) (inst2 c i v) ≐ inst2 f (inst2 p j (pairT i u)) v := by
    ipra_elim row.andE₂ at j with [hj]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,coset_dot _ _ _ _ _ row.andE₁,natEq e,
    natEq (relative_at p (restrict w f) _ _ _ _),natEq (restrict_at _ _ _ _ _),
    natEq (relative_at p w _ _ _ _),Q.mk_mul,map_mul,_root_.mul_comm]

theorem coset_factor (w : PTm 2) (y : PTm n) (h : Γ ⊢[PRAAx] cosets p f c G J u v) :
    Γ ⊢[PRAAx] factor (relative p (restrict w f)) (relative p w) (basis c)
      G J (pairT u (pairT y v)) (pairT u y) v := by
  unfold factor factorRow
  ipra_enter [hi,hj] with [h] using [subst_factorAt,subst_cosets]
  exact coset_at w _ h hi hj

#print axioms coset_factor

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
