import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPairing

/-! The finite pairing depends only on the packed words of the two rows. This lets the changed directions be calculated at higher precision before reducing. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open WordField (power subst_power)
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameRow (p D A B i m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    fieldCell (Syn.shift p) (Syn.shift D) (Syn.shift A) (Syn.shift i) (var 0) ≐
    fieldCell (Syn.shift p) (Syn.shift D) (Syn.shift B) (Syn.shift i) (var 0))
ipra_subst sameRow [Syn.subst_shift,Syn.shift_subst]

theorem same_row_at (p D A B i m k : PTm n)
    (h : Γ ⊢[PRAAx] sameRow p D A B i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] fieldCell p D A i k ≐ fieldCell p D B i k := by
  ipra_elim h at k with [hk] using [sameRow,subst_fieldCell]

theorem paired_term_congr (p D e X Y U V i j k : PTm n)
    (hx : Γ ⊢[PRAAx] fieldCell p D X i k ≐ fieldCell p D U i k)
    (hy : Γ ⊢[PRAAx] fieldCell p D Y j k ≐ fieldCell p D V j k) :
    Γ ⊢[PRAAx] pairedTerm p D e X Y i j k ≐ pairedTerm p D e U V i j k := by
  unfold pairedTerm
  refine times_congr p D ?_ hy
  ipra_rw [hx] using [subst_twist]

theorem pairing_congr (p D e X Y U V i j m : PTm n)
    (hx : Γ ⊢[PRAAx] sameRow p D X U i m) (hy : Γ ⊢[PRAAx] sameRow p D Y V j m) :
    Γ ⊢[PRAAx] pairing p D e X Y i j m ≐ pairing p D e U V i j m := by
  ipra_induct_upto m using [subst_pairing]
  · exact (pairing_zero _ _ _ _ _ _ _).eqTrans (pairing_zero _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hk] with [hx,hy] using [subst_sameRow,subst_pairing]
    ipra_scope k sh Δ shifting [p,D,e,X,Y,U,V,i,j]
    have term := paired_term_congr p' D' e' X' Y' U' V' i' j' k
      (same_row_at _ _ _ _ _ _ _ hx hk) (same_row_at _ _ _ _ _ _ _ hy hk)
    exact (pairing_next _ _ _ _ _ _ _ _).eqTrans
      ((WordField.congr_plus p' D' ih term).eqTrans (pairing_next _ _ _ _ _ _ _ _).eqSymm)

theorem pack_zero_at (p D X l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] lt l D) (z : Γ ⊢[PRAAx] packResidueVector p D X ≐ zero) :
    Γ ⊢[PRAAx] rem (entry X l) p ≐ zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact (pack_residue_vector_at p D X l pos hl).eqSymm.eqTrans
    ((digit_congr (.eqRefl p) z (.eqRefl l)).eqTrans (coef_zero_word pos l))

#print axioms same_row_at
#print axioms paired_term_congr
#print axioms pairing_congr
#print axioms pack_zero_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
