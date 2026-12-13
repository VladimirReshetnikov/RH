import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistModel

/-! A common determinant twist may be applied after identifying a live
pivot. For sites carrying no twist, the stored determinant is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twistData (p F S H X D : PTm n) :=
  pairT (pairT p F) (pairT (pairT S H) (pairT X D))
ipra_subst twistData

def twistBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  liftPower (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT c) (var 0)) (entry (sndT c) (var 0))

def twistProduct (p F S H X D Q : PTm n) :=
  liftedProduct twistBody p F S H Q (twistData p F S H X D)
ipra_subst twistProduct

theorem twist_body_at (p F S H X D s : PTm n) :
    Γ ⊢[PRAAx] inst2 twistBody s (twistData p F S H X D) ≐
      liftPower p F S H (entry X s) (entry D s) := by
  ipra_eval [twistData,twistBody,subst_entry,subst_liftPower]

theorem twist_body_live (p F S H X D s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ok : Γ ⊢[PRAAx] (entry D s ≐ zero) ⋎ neg (packResidueVector p F (entry X s) ≐ zero)) :
    Γ ⊢[PRAAx] neg (packResidueVector p F (inst2 twistBody s (twistData p F S H X D)) ≐ zero) := by
  ipra_rw [twist_body_at] using [subst_packResidueVector]
  ipra_rcases ok as hz | hx with [hp,hF]
  · ipra_rw [hz] using [subst_packResidueVector,subst_liftPower]
    have nz := (WordField.identity (WordField.first_valid hp hF)).andE₂
    exact .impI (nz.wk.impE ((packed_fold_zero (var 1) p F S H (entry X s) hp hF).eqSymm.wk.eqTrans Prf.hyp0))
  · exact twist_power_nonzero _ _ _ _ _ _ hp hF hx

variable {M : PRAModel} {x : M.V}

theorem twist_product_witness (g : Generated M x) (p F S H X D Q Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x)
    (sites : ∀ s : PTm 1, lt s Q ∈ theory M x →
      (entry D s ≐ zero) ∈ theory M x ∨ (packResidueVector p F (entry X s) ≐ zero) ∉ theory M x)
    (hi : lt i F ∈ theory M x)
    (live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x) :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧
      (rem (entry (liftMul p F S H (twistProduct p F S H X D Q) Y) l) (pw p (succ H)) ≐ zero) ∉ theory M x := by
  apply twist_witness_mod g p F S H _ Y i hp hF _ hi live
  have all : twistFactors twistBody p F Q (twistData p F S H X D) ∈ theory M x := by
    unfold twistFactors
    rw [all_iff g]
    simp only [Fm.subst_imp,neg,Fm.subst_eq,subst_lt,subst_packResidueVector,subst_inst2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_zero]
    intro s hs
    have ok : ((entry D s ≐ zero) ⋎ neg (packResidueVector p F (entry X s) ≐ zero)) ∈ theory M x := sites s hs
    have use := prepend ok (prepend hp (prepend hF (by simp [Uses] : Uses (theory M x) [])))
    exact close (maximal M x) use (twist_body_live p F S H X D s (item use 1) (item use 2) (item use 0))
  have use := prepend all (prepend hp (prepend hF (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) use (twist_fold_nonzero twistBody p F S H Q _ (item use 1)
    (item use 2) (item use 0))

#print axioms twist_body_at
#print axioms twist_body_live
#print axioms twist_product_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
