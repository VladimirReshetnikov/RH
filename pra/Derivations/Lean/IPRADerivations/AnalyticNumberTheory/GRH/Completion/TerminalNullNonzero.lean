import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullUnimodular
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.Foundations.RuntimePermutationInverse
import IPRADerivations.Core.BlockSum

/-! Every retained determinant term uses the specified row at its permutation preimage. A unit determinant rules out an entirely zero row, including in dimension one. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)
open Primes (prime)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit retained_valid retained_bound checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage preimage_spec)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueDeterminant
  (productTerm product_term_zero_at residueDeterminant signedResidueTerm subst_signedResidueTerm
    residue_determinant_as_signed_sum_at)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroLine (g h i d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    zeroCoordinates (cell (Syn.shift g) (Syn.shift i) (var 0)) (Syn.shift d))
ipra_subst zeroLine [Syn.subst_shift,Syn.shift_subst]

theorem zero_line_at (g h i d j : PTm n)
    (z : Γ ⊢[PRAAx] zeroLine g h i d) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] zeroCoordinates (cell g i j) d := by
  ipra_elim z at j with [hj] using [zeroLine,subst_zeroCoordinates,subst_cell]

private theorem zero_factor (q T d U g h i s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hs : Γ ⊢[PRAAx] lt s (count h))
    (z : Γ ⊢[PRAAx] zeroLine g h i d) :
    Γ ⊢[PRAAx] zeroCoordinates (productTerm q T d U g h s) d := by
  let w := wordCode h s
  let j := preimage h w i
  have found := preimage_spec h w i (retained_bound h s hs)
    ((checker_reflection h w).iffMpr (retained_valid h s hs)) hi
  exact product_term_zero_at q T d U g h s j found.andE₁
    (zero_coordinates_congr d (entry_congr (entry_congr (.eqRefl g) found.andE₂.eqSymm) (.eqRefl j))
      (zero_line_at g h i d j z found.andE₁))

theorem zero_row_det (q T d U g h i l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hl : Γ ⊢[PRAAx] lt l d) (z : Γ ⊢[PRAAx] zeroLine g h i d) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T d U g h) l ≐ zero := by
  have read : Γ ⊢[PRAAx] entry (residueDeterminant q T d U g h) l ≐
      rem (ap2 (sumF zero) (count h) zero) q := by
    refine residue_determinant_as_signed_sum_at zero q T d U g h l zero hl ?_
    ipra_enter [hs] with [hi,hl,z] using [inst2,subst_zeroLine,subst_signedResidueTerm,subst_count]
    ipra_scope s sh Δ shifting [q,T,d,U,g,h,i,l]
    have term := zero_factor q' T' d' U' g' h' i' s hi hs z
    exact ((congrMul (.eqRefl _) (zero_coordinates_at _ _ _ term hl)).eqTrans (mul_zero _)).eqSymm
  exact read.eqTrans ((congrAp2 remF (sum_zeroB (count h) zero) (.eqRefl q)).eqTrans (rem_zero q))

theorem row_nonzero (p D S g h i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i h) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] unimodular P C g h) →
    (Γ ⊢[PRAAx] neg (zeroLine g h i (width P))) := by
  intro P C uni
  have f := raw_packet_tensor_unit_fields (Γ := Γ) (pw p (succ zero)) D C S
  have hl : Γ ⊢[PRAAx] lt zero (width P) := le_congr (.eqRefl one) f.andE₂.andE₁.eqSymm hD
  have oneAt := (unit_at P C g h zero uni hl).eqTrans
    ((monic_raw_unit_digit_at _ D (polynomial p D) S zero (big hp) hD (fits D hp) hl).eqTrans
      (eqb_of_eq (.eqRefl zero)))
  exact .impI (succ_ne_zero' _ (oneAt.wk.eqSymm.eqTrans
    (zero_row_det (modulus P) (productTable P C) (width P) (unit P) g h i zero hi.wk hl.wk Prf.hyp0)))

#print axioms zero_line_at
#print axioms zero_row_det
#print axioms row_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
