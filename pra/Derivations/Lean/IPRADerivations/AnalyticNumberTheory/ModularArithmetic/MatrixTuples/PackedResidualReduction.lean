import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReductionSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection

/-! # Reduction of differences and residual matrices

At the original modulus adding back B gives A + 0, which retains
only the packed digits. After reduction the code is bounded, so the
zero summand can be dropped even for an unrestricted input A. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.WordTranslations (minus)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m k : PTm n}

theorem changeBase_sub (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m k (sub Q m k A B) ≐
      sub p m k (changeBase Q p m k A) (changeBase Q p m k B) := by
  let D := minus Q (k*m) B
  have cancel : Γ ⊢[PRAAx] add Q m k B (sub Q m k A B) ≐ add Q m k A zero :=
    ipra_chain [← add_assoc m k B A D hQ,add_eq Q m k (add_comm m k B A hQ) (.eqRefl D),
      add_assoc m k A B D hQ,add_eq Q m k (.eqRefl A) (GRH.padd_neg Q (k*m) hQ B)]
  have sum : Γ ⊢[PRAAx] add p m k (changeBase Q p m k B) (changeBase Q p m k (sub Q m k A B)) ≐
      changeBase Q p m k A :=
    ipra_chain [← changeBase_add m k B _ hp hQ h,changeBase_eq Q p m k cancel,
      changeBase_add m k A zero hp hQ h,add_eq _ _ _ (.eqRefl _) (changeBase_zero m k hp hQ),
      add_zero hp (changeBase_lt Q m k A hp)]
  exact (sub_add_left (changeBase Q p m k B) hp (changeBase_lt Q m k (sub Q m k A B) hp)).eqSymm.eqTrans
    (add_eq p m k sum (.eqRefl _))

theorem changeBase_residual (m k X Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (residual Q m k X Y) ≐
      residual p m k (changeBase Q p m k X) (changeBase Q p k m Y) := by
  have u := le_trans Common.one_le_two hp
  have v := le_trans Common.one_le_two hQ
  unfold residual
  refine (changeBase_sub _ _ u v h).eqTrans ?_
  ipra_rw [changeBase_unit m hp hQ,changeBase_mul m k m X Y u v h] using [subst_sub]

#print axioms changeBase_sub
#print axioms changeBase_residual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
