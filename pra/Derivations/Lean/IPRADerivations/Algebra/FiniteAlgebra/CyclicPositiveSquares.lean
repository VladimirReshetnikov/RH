import IPRADerivations.Algebra.FiniteAlgebra.CyclicCauchy
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation

/-! # Adjoint squares in the rational cyclic ring

Products and unit dilations preserve the form X* X. Its constant
coefficient is nonnegative in iPRA for any packed representative,
since reducing a vector preserves the rational value of each entry. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive eq_le)
open RationalDivision (rationalEq_recode)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u X Y : PTm n}

/-- A single adjoint square in the quotient ring of the current context. -/
def IsSquare (hd : Γ ⊢[PRAAx] le two d) (s : Carrier Γ d) : Prop :=
  ∃ x : Carrier Γ d, s = adjoint hd x * x

theorem IsSquare.adjoint_mul (hd : Γ ⊢[PRAAx] le two d) (x : Carrier Γ d) :
    IsSquare hd (adjoint hd x * x) :=
  ⟨x,rfl⟩

theorem IsSquare.mul_adjoint (hd : Γ ⊢[PRAAx] le two d) (x : Carrier Γ d) :
    IsSquare hd (x * adjoint hd x) :=
  ⟨x,_root_.mul_comm ..⟩

variable {hd : Γ ⊢[PRAAx] le two d} {s t : Carrier Γ d}

theorem IsSquare.selfAdjoint (h : IsSquare hd s) : adjoint hd s = s := by
  obtain ⟨x,rfl⟩ := h
  rw [map_mul,adjoint_involutive,_root_.mul_comm]

theorem IsSquare.mul (h : IsSquare hd s) (k : IsSquare hd t) : IsSquare hd (s*t) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  refine ⟨x*y,?_⟩
  rw [map_mul,_root_.mul_mul_mul_comm]

theorem IsSquare.four_square (h : IsSquare hd s) : IsSquare hd (4 * s^2) := by
  refine ⟨s + s,?_⟩
  rw [map_add,h.selfAdjoint]
  ring

/-- Two skew elements give simultaneous upper and lower bounds for
their cross term after weighting by any two adjoint squares. -/
theorem IsSquare.skew_pair {J K : Carrier Γ d} (h : IsSquare hd s) (k : IsSquare hd t)
    (hj : adjoint hd J = -J) (hk : adjoint hd K = -K) :
    let M := (-J^2 * s) * t + s * (-K^2 * t)
    let L := -(2 * (s * J)) * (K * t)
    IsSquare hd (M + L) ∧ IsSquare hd (M - L) := by
  dsimp only
  constructor
  · have hsq := (h.mul k).mul (IsSquare.adjoint_mul hd (J + K))
    convert hsq using 1
    rw [map_add,hj,hk]
    ring
  · have hsq := (h.mul k).mul (IsSquare.adjoint_mul hd (J - K))
    convert hsq using 1
    rw [map_sub,hj,hk]
    ring

theorem IsSquare.dilate (h : IsSquare hd s) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    IsSquare hd (dilation hd hu s) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨dilation hd hu x,?_⟩
  rw [map_mul,adjoint_dilation]

theorem IsSquare.mul_vector (h : IsSquare hd (ofVector Γ d X))
    (k : IsSquare hd (ofVector Γ d Y)) :
    IsSquare hd (ofVector Γ d (times d X Y)) :=
  h.mul k

theorem IsSquare.dilate_vector (h : IsSquare hd (ofVector Γ d X))
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    IsSquare hd (ofVector Γ d (LeanProofs.IPRA.Algebra.FiniteAlgebra.dilate d u X)) :=
  h.dilate hu

theorem IsSquare.nonnegative (h : IsSquare hd (ofVector Γ d Y)) :
    Γ ⊢[PRAAx] rationalLE scalarZero (entry Y zero) := by
  obtain ⟨x,hx⟩ := h
  revert hx
  induction x using vector_ind Γ d
  rename_i X
  intro hx
  have hp := le_trans Common.one_le_two hd
  have e : Γ ⊢[PRAAx] times d (cyclicConjugate d X) X ≐ reduce d Y := by
    refine of_exact Γ d (reduce_product _ _ _ _) (reduce_twice _ _) ?_
    rw [of_times,of_conjugate _ hd,of_reduce,hx]
  have read := (entry_congr e (.eqRefl zero)).eqTrans (reduce_at Y (i := zero) hp)
  exact transitive (rationalLE_congr (.eqRefl _) read (cyclic_square_nonnegative X hp))
    (eq_le (rationalEq_recode _))

theorem IsSquare.nonnegative_of_eq (h : IsSquare hd s) (e : ofVector Γ d Y = s) :
    Γ ⊢[PRAAx] rationalLE scalarZero (entry Y zero) :=
  IsSquare.nonnegative (e.symm ▸ h : IsSquare hd (ofVector Γ d Y))

#print axioms IsSquare.adjoint_mul
#print axioms IsSquare.mul_adjoint
#print axioms IsSquare.selfAdjoint
#print axioms IsSquare.mul
#print axioms IsSquare.four_square
#print axioms IsSquare.skew_pair
#print axioms IsSquare.dilate
#print axioms IsSquare.mul_vector
#print axioms IsSquare.dilate_vector
#print axioms IsSquare.nonnegative
#print axioms IsSquare.nonnegative_of_eq

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
