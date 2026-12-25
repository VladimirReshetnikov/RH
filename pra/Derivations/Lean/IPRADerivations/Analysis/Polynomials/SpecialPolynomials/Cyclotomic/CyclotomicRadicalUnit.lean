import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductIdentity
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalMultiplication

/-! # The constant basis vector of the radical multiplication table

Multiplication by the constant column preserves the block index. Inside
that block the monic product by X^0 preserves every coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_length cyclotomic_row_shape)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalFirstBlock (block block_standard)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans matEq_symm matMul_congr_left matMul_congr_right)
open RationalPowerColumn (ascending_congr ascending_standard product_unit)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol algMul regRep_stdCol subst_algCoords isAlgRightUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P d i : PTm n}

theorem modulus_data (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] length (cyclotomicRow P) ≐ phi P ⋏ rowShape (cyclotomicRow P) (phi P) zero := by
  have deg := cyclotomic_degree_phi P hP
  exact .andI ((cyclotomic_row_length P).eqTrans deg)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
      (.eqRefl _) deg (.eqRefl _) (cyclotomic_row_shape P))

theorem reduced_swap (b c : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] reduced P b c ≐ reduced P c b := by
  have h := modulus_data hP
  exact RationalMonicProductIdentity.swap _ _ _ _ (phi_positive hP) h.andE₁ h.andE₂

theorem reduced_zero_right (b : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] matEq (reduced P b zero) (basis (phi P) b) (phi P) one := by
  have h := modulus_data hP
  exact product_unit (basis (phi P) b) h.andE₁ h.andE₂

theorem reduced_zero_left (b : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] matEq (reduced P zero b) (basis (phi P) b) (phi P) one :=
  matEq_trans (RationalLiftChainExchange.matEq_of_eq (reduced_swap zero b hP))
    (reduced_zero_right b hP)

theorem table_right_unit {A E : PTm n} (hP : Γ ⊢[PRAAx] le one P)
    (dim : Γ ⊢[PRAAx] d ≐ N*phi P) (hi : Γ ⊢[PRAAx] lt i d)
    (tab : Γ ⊢[PRAAx] tableEntry N P A E d i zero) :
    Γ ⊢[PRAAx] matEq (algMul E d (stdCol d i) (stdCol d zero)) (stdCol d i) d one := by
  let h := phi P
  have qr := div_mod_at (x := i) (Common.pos_of_one_le (phi_positive hP))
  have hu := kron_quo_lt (lt_congr (.eqRefl i) dim hi)
  have s := (congrAdd (.eqRefl (quo i h)) (quo_zero (Γ := Γ) h)).eqTrans (add_zero _)
  have step := tab.andE₁.impE (lt_congr s.eqSymm (.eqRefl _) hu)
  ipra_rw [s,rem_zero h] at step using [subst_matEq,subst_intoBlock,subst_reduced]
  have unit := matEq_trans (ascending_congr (reduced_zero_right (rem i h) hP))
    (ascending_standard qr.andE₂)
  have back := (congrAdd (mul_comm (quo i h) h) (.eqRefl (rem i h))).eqTrans qr.andE₁.eqSymm
  have basisCol := block_standard hu dim qr.andE₂
  ipra_rw [back] at basisCol using [subst_matEq,subst_stdCol]
  exact matEq_trans step (matEq_trans
    (matMul_congr_right (block N h (quo i h)) d h one unit) basisCol)

theorem basis_right_unit (A : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (dim : Γ ⊢[PRAAx] d ≐ N*phi P) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (algMul (multiplication N P A d) d (stdCol d i) (stdCol d zero))
      (stdCol d i) d one :=
  table_right_unit hP dim hi (multiplication_entry N P A hi
    (k := zero) (le_trans (Common.one_le_succ i) hi))

theorem right_unit (A : PTm n) (hP : Γ ⊢[PRAAx] le one P) (dim : Γ ⊢[PRAAx] d ≐ N*phi P) :
    Γ ⊢[PRAAx] isAlgRightUnit (multiplication N P A d) (stdCol d zero) d := by
  unfold isAlgRightUnit
  ipra_enter [hi] with [hP,dim] using [subst_matEq,subst_algCoords,subst_entry,
    subst_stdCol,subst_multiplication,phi]
  ipra_scope i _ _ shifting [N,P,A,d]
  have reg := regRep_stdCol (multiplication N' P' A' d') d' i hi
  exact matEq_trans (matMul_congr_left (stdCol d' zero) d' d' one (matEq_symm reg))
    (basis_right_unit A' hP dim hi)

#print axioms modulus_data
#print axioms reduced_swap
#print axioms reduced_zero_right
#print axioms reduced_zero_left
#print axioms table_right_unit
#print axioms basis_right_unit
#print axioms right_unit

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
