import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveDualColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRowSelection

/-! # Normalized residue rows and their dual columns

If each unit row sends X to one, applying the complementary selectors
to X supplies a table of columns dual to any prefix of the unit rows.
The normalization also detects the row at one modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open Totient (phi)
open ReducedResidues (labels subst_labels below label_unit label_delta)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect peDivRect_at peDivRect_matMul_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt divisibleAt symmAt transAt eqAt nat_scale_congr)
open RationalPrimeSumFloor (subst_atLeast)
open RationalPrimeValuationOrder (value_one zle_congr)
open RationalRowLookup (columnsIntegral dual dualRow dualEntry subst_dualEntry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H r u i j : PTm n}

def normalized (q M H X m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    modAt (Syn.shift q) one (matMul (nextRow (Syn.shift H) (var 0) (Syn.shift m))
      (Syn.shift X) one (Syn.shift m) one) (identityMat one) one one)

ipra_subst normalized [↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow,subst_identityMat,
  Syn.subst_shift,Syn.shift_subst]

theorem normalized_at (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one (matMul (nextRow H u m) X one m one) (identityMat one) one one := by
  ipra_elim norm at u with [hu,unit] using
    [normalized,↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow,subst_identityMat]

theorem normalized_live (hq : Γ ⊢[PRAAx] prime q) (hm : Γ ⊢[PRAAx] le two M)
    (hx : Γ ⊢[PRAAx] integralRect q X m one) (norm : Γ ⊢[PRAAx] normalized q M H X m) :
    Γ ⊢[PRAAx] neg (peDivRect q one (nextRow H one m) one m) := by
  have read := normalized_at (u := one) norm hm (Gcd.coprime_symm (coprime_one M))
  ipra_enter [kill] with [hq,hx,read]
  have bad := divisibleAt hq (symmAt hq read) (peDivRect_matMul_right hq kill hx)
  have d := peDivRect_at hq bad (zero_lt_succ zero) (zero_lt_succ zero)
  ipra_rw [identityMat_diag one zero zero (zero_lt_succ zero) (zero_lt_succ zero) (.eqRefl _)]
    at d using [subst_atLeast]
  have unit := value_one _ hq
  have z := ZT.le_of_ofNat_le (zle_congr (ZT.eq_refl (ZT.ofNat one)) unit.andE₂
    (d.impE unit.andE₁))
  exact succ_ne_zero (le_antisymm z (zero_le one))

def dualData (q h T X m : PTm n) := pairT (pairT q h) (pairT (pairT T X) m)
ipra_subst dualData [subst_pairT]

def dualBody : PTm 2 :=
  let qh := fstT (var 1)
  let tx := fstT (sndT (var 1))
  dualColumn (fstT qh) (sndT qh) (fstT tx) (sndT tx) (sndT (sndT (var 1))) (var 0)

theorem dualBody_at (q h T X m i : PTm n) :
    Γ ⊢[PRAAx] inst2 dualBody i (dualData q h T X m) ≐ dualColumn q h T X m i := by
  ipra_eval! [dualBody,dualData,subst_dualColumn]

theorem dual_table_integral (h M r : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one) :
    Γ ⊢[PRAAx] columnsIntegral dualBody q (labels M) m r (dualData q h T X m) := by
  unfold columnsIntegral
  ipra_enter [_hj] with [hq,ht,hx] using
    [subst_prime,subst_integerRect,subst_integralRect,subst_inst2,subst_entry,subst_labels,subst_dualData]
  ipra_rw [dualBody_at] using [subst_integralRect]
  exact dualColumn_integral _ _ hq ht hx

theorem dual_entry (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (hx : Γ ⊢[PRAAx] integralRect q X m one) (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hi : Γ ⊢[PRAAx] lt i (phi M)) (hj : Γ ⊢[PRAAx] lt j (phi M)) :
    Γ ⊢[PRAAx] dualEntry dualBody q one (labels M) H m (dualData q h T X m) i j := by
  have row := (split_at rows (below M i hi)).andE₁.impE (label_unit hi)
  have read := normalized_at norm (below M i hi) (label_unit hi)
  unfold dualEntry
  ipra_rw [dualBody_at] using [subst_modAt,subst_matMul]
  exact transAt hq (dualColumn_read hq hh level (below M i hi) (below M j hj)
    ht hx row.andE₁ row.andE₂ read) (eqAt hq (nat_scale_congr _ _ _ (label_delta hi hj)))

theorem dual_table (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le r (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m) :
    Γ ⊢[PRAAx] dual dualBody q one (labels M) H m r (dualData q h T X m) := by
  unfold dual dualRow
  ipra_enter [hi,hj] with [hq,hh,level,size,ht,hx,rows,norm] using
    [subst_prime,PTm.subst_pred,phi,subst_ap2,subst_integerRect,subst_integralRect,subst_splitRows,
      subst_normalized,subst_dualEntry,subst_labels,subst_dualData]
  exact dual_entry hq hh level ht hx rows norm (lt_of_lt_of_le hi size) (lt_of_lt_of_le hj size)

#print axioms subst_normalized
#print axioms normalized_at
#print axioms normalized_live
#print axioms subst_dualData
#print axioms dualBody_at
#print axioms dual_table_integral
#print axioms dual_entry
#print axioms dual_table

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
