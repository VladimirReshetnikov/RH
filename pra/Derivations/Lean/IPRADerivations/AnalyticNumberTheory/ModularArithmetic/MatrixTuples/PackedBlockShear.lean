import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Block shears act on both sides of a triangular matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k t D Z T V : PTm n}

def blockShear (p N k t V : PTm n) := triangular p N k t (unit p k) V (unit p t)

ipra_subst blockShear [subst_triangular,subst_unit]

theorem blockShear_lt (V : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ k+t) :
    Γ ⊢[PRAAx] lt (blockShear p N k t V) (size p N N) := triangular_lt _ _ _ hp hn

theorem blockShear_left (V : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (hd : Γ ⊢[PRAAx] lt D (size p k k)) (hz : Γ ⊢[PRAAx] lt Z (size p k t))
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p N N N (blockShear p N k t V) (triangular p N k t D Z T) ≐
      triangular p N k t D (add p k t (mul p k t t V T) Z) T := by
  have u := le_trans Common.one_le_two hp
  exact (triangular_product _ _ _ _ _ _ hp hn).eqTrans
    (triangular_eq _ _ _ _ (unit_mul hp hd) ((add_eq _ _ _ (unit_mul hp hz) (.eqRefl _)).eqTrans
      (add_comm _ _ _ _ u)) (unit_mul hp ht))

theorem blockShear_right (V : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (hd : Γ ⊢[PRAAx] lt D (size p k k)) (hz : Γ ⊢[PRAAx] lt Z (size p k t))
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N k t D Z T) (blockShear p N k t V) ≐
      triangular p N k t D (add p k t (mul p k k t D V) Z) T :=
  (triangular_product _ _ _ _ _ _ hp hn).eqTrans (triangular_eq _ _ _ _ (mul_unit hp hd)
    (add_eq _ _ _ (.eqRefl _) (mul_unit hp hz)) (mul_unit hp ht))

theorem blockShear_basis (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (hv : Γ ⊢[PRAAx] lt V (size p k t)) :
    Γ ⊢[PRAAx] basisChange p N (blockShear p N k t V) (blockShear p N k t (sub p k t zero V)) := by
  have u := le_trans Common.one_le_two hp
  refine .andI (blockShear_lt _ u hn) (.andI (blockShear_lt _ u hn) ?_)
  refine (blockShear_right _ hp hn (unit_lt _ u) (sub_lt _ _ _ _ u) (unit_lt _ u)).eqTrans
    (Prf.eqTrans ?_ (triangular_identity hp hn))
  exact triangular_eq _ _ _ _ (.eqRefl _) ((add_eq _ _ _ (unit_mul hp hv) (.eqRefl _)).eqTrans
    (add_sub_left _ u (zero_lt _ _ u))) (.eqRefl _)

#print axioms blockShear_left
#print axioms blockShear_right
#print axioms blockShear_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
