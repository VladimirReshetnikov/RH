import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisBlock
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearBasis

/-! # Converting a proper cyclic restriction to an adapted companion basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t P Q D T Z A K J : PTm n}

theorem properLineBasis_of_cyclic (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (ht : Γ ⊢[PRAAx] le one t)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (f : Γ ⊢[PRAAx] fixesFirst p N K)
    (e : Γ ⊢[PRAAx] conjugate p N K J A ≐ triangular p N k t D Z T)
    (a : Γ ⊢[PRAAx] lt D (size p k k)) (r : Γ ⊢[PRAAx] lt T (size p t t))
    (d : Γ ⊢[PRAAx] frameTest p k k D ≐ one) (c : Γ ⊢[PRAAx] cyclicLineBasis p k D P Q) :
    Γ ⊢[PRAAx] properLineBasis p N k l t A (conjugate p k P Q D) (mul p k k t P Z) T
      (mul p N N N (liftBasis p N k t P) K) (mul p N N N J (liftBasis p N k t Q)) := by
  have u := le_trans Common.one_le_two hp
  have x := liftBasis_basis hp hn c.andE₁
  have y := liftBasis_first u hn (le_of_eq_add hk) c.andE₂.andE₁
  have z := conjugate_frame hp c.andE₁ a d
  refine .andI (.andI hn (.andI hk ht))
    (.andI (.andI (basisChange_comp hp b x) (.andI (fixesFirst_product hp y f) ?_))
      (.andI (.andI (mul_lt _ _ _ _ _ u) r) (.andI c.andE₂.andE₂ z)))
  exact (conjugate_comp _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) e) (.eqRefl _)).eqTrans (liftBasis_conjugate _ _ _ _ hp hn r))

theorem properLineBasis_of_transpose (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (f : Γ ⊢[PRAAx] fixesFirst p N K)
    (e : Γ ⊢[PRAAx] conjugate p N K J A ≐ triangular p N k t D Z T)
    (a : Γ ⊢[PRAAx] lt D (size p k k)) (r : Γ ⊢[PRAAx] lt T (size p t t))
    (c : Γ ⊢[PRAAx] companion p k (transpose p k k D)) :
    let P := lineRows p k D
    let Q := frameInverse p k k P
    Γ ⊢[PRAAx] properLineBasis p N k l t A (conjugate p k P Q D) (mul p k k t P Z) T
      (mul p N N N (liftBasis p N k t P) K) (mul p N N N J (liftBasis p N k t Q)) := by
  have u := le_trans Common.one_le_two hp
  have m := conjugate_frame hp b ha g
  ipra_rw [e] at m using [subst_frameTest]
  have d := triangular_frame hp hn m
  have v := unit_lt k u
  have w := frameTest_of v ((mul_eq p k k k (.eqRefl _) (cyclicColumns_unit hp a c)).eqTrans (unit_mul hp v))
  exact properLineBasis_of_cyclic hp hn hk ht b f e a r d (line_basis hp (le_of_eq_add hk) a d w)

#print axioms properLineBasis_of_cyclic
#print axioms properLineBasis_of_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
