import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalFactors

/-! # Multiplication by a basis monomial as a block shift

Test the action on a column X^c in block u. The quotient of the
exponent sum counts the factors of A, and the remainder specifies
the output block. -/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockCarry (factor subst_factor)
open RationalBlockShift (shifts subst_step)
open RationalFirstBlock (block subst_block block_standard block_bound)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol algMul subst_algMul regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N d i u c : PTm n}

private theorem product_column {k : PTm n} (A : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (dim : Γ ⊢[PRAAx] d ≐ N * phi P) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq (algMul (multiplication N P A d) d (stdCol d i) (stdCol d k))
      (matMul (block N (phi P) (rem (quo i (phi P)+quo k (phi P)) N))
        (matMul (factor (op P A) (op P (basis (phi P) (rem i (phi P)))) (phi P)
          (quo (quo i (phi P)+quo k (phi P)) N)) (stdCol (phi P) (rem k (phi P)))
          (phi P) (phi P) one) d (phi P) one) d one := by
  have hs := kron_quo_lt (lt_congr (.eqRefl _) dim hi)
  have hu := kron_quo_lt (lt_congr (.eqRefl _) dim hk)
  have hc := (div_mod_at (x := k) (Common.pos_of_one_le (phi_positive hP))).andE₂
  have tab := multiplication_entry N P A hi hk
  let t := quo i (phi P)+quo k (phi P)
  ipra_rcases lt_or_le t N as below | above with [tab,hs,hu,hP,hc]
  · have r := Order.no_carry below
    ipra_rw [r.andE₁,r.andE₂] using [subst_matEq,subst_matMul,subst_factor,subst_block]
    exact matEq_trans (tab.andE₁.impE below)
      (matMul_congr_right _ d _ one (matEq_symm (factor_reduced A (rem i (phi P)) hP hc)))
  · have r := Order.single_carry hs hu above
    ipra_rw [r.andE₁,r.andE₂] using [subst_matEq,subst_matMul,subst_factor,subst_block]
    exact matEq_trans (tab.andE₂.impE above)
      (matMul_congr_right _ d _ one (matEq_symm (factor_wrapped A (rem i (phi P)) hP hc)))

private theorem column (A : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (dim : Γ ⊢[PRAAx] d ≐ N * phi P) (hi : Γ ⊢[PRAAx] lt i d)
    (hu : Γ ⊢[PRAAx] lt u N) (hc : Γ ⊢[PRAAx] lt c (phi P)) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (entry (multiplication N P A d) i) (block N (phi P) u) d d (phi P))
        (stdCol (phi P) c) d (phi P) one)
      (matMul (matMul (block N (phi P) (rem (quo i (phi P)+u) N))
        (factor (op P A) (op P (basis (phi P) (rem i (phi P)))) (phi P) (quo (quo i (phi P)+u) N))
        d (phi P) (phi P)) (stdCol (phi P) c) d (phi P) one) d one := by
  let h := phi P
  let E := multiplication N P A d
  let k := u*h+c
  have product := product_column A hP dim hi (block_bound hu dim hc)
  have qr := div_mod_unique_at (Common.pos_of_one_le (phi_positive hP))
    (congrAdd (mul_comm u h) (.eqRefl c)) hc
  ipra_rw [qr.andE₁,qr.andE₂] at product using
    [subst_matEq,subst_matMul,subst_block,subst_stdCol,subst_factor,rem,quo]
  have input : Γ ⊢[PRAAx] matEq
      (matMul (matMul (entry E i) (block N h u) d d h) (stdCol h c) d h one)
      (algMul E d (stdCol d i) (stdCol d k)) d one :=
    ipra_chain matEq_trans [
      matMul_assoc (entry E i) (block N h u) (stdCol h c) d d h one,
      matMul_congr_right (entry E i) d d one (block_standard hu dim hc),
      matMul_congr_left (stdCol d k) d d one (matEq_symm (regRep_stdCol E d i hi))]
  exact matEq_trans input (matEq_trans product (matEq_symm (matMul_assoc _ _ _ d h h one)))

theorem basis_shift (A : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (dim : Γ ⊢[PRAAx] d ≐ N * phi P) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] shifts (entry (multiplication N P A d) i)
      (op P (basis (phi P) (rem i (phi P)))) (op P A) N (phi P) d (quo i (phi P)) := by
  unfold shifts
  ipra_enter [hu] with [hP,dim,hi] using
    [subst_step,subst_entry,subst_multiplication,subst_op,subst_basis,quo,rem,phi]
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hc] with [hP,dim,hi,hu] using [subst_matEq,subst_matMul,subst_stdCol,
    subst_block,subst_factor,subst_entry,subst_multiplication,subst_op,subst_basis,quo,rem,phi]
  exact column _ hP dim hi hu hc

#print axioms basis_shift

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
