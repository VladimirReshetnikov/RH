import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle

/-! An actual generated character with principal square has only the
identity and half-turn exponents on its units. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterDigits

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count rawAt block_entry)
open RawExponentTableProgram (rawDigit totientT)
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (source_support_at sourceDigit_read source_product_at digitMul_units)
open GeneratedCharacterSquare (squareSourceDigit subst_squareSourceDigit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The computed square has no nonidentity exponent at any live slot. -/
def squarePrincipal (q o : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ le (squareSourceDigit (Syn.shift q) (Syn.shift o) (var 0)) one)

ipra_subst squarePrincipal [subst_squareSourceDigit,Syn.subst_shift,Syn.shift_subst,
  one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem principal_square_at (q o r : PTm n)
    (h : Γ ⊢[PRAAx] squarePrincipal q o) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] le (squareSourceDigit q o r) one := by
  have x : Γ ⊢[PRAAx] lt r q ⟶ le (squareSourceDigit q o r) one := by
    simpa only [squarePrincipal,Fm.subst_imp,subst_lt,subst_le,subst_squareSourceDigit,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using h.allE r
  exact .impE x hr

/-- Division by the positive order distinguishes zero from the unique
possible nonzero exponent of order at most two. -/
theorem zero_or_half (e H : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (he : Γ ⊢[PRAAx] lt e H) (h : Γ ⊢[PRAAx] rem (e+e) H ≐ zero) :
    Γ ⊢[PRAAx] e ≐ zero ⋎ e+e ≐ H := by
  let Q := quo (e+e) H
  have short : Γ ⊢[PRAAx] lt (e+e) (H*two) :=
    le_trans (le_of_eq_add (d := one) (by ipra_ring))
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ he he))
  have qSmall : Γ ⊢[PRAAx] lt Q two := Division.quo_lt_of_lt_mul hH short
  have exactDivision : Γ ⊢[PRAAx] e+e ≐ H*Q :=
    (div_mod_at (x := e+e) hH).andE₁.eqTrans
      ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))
  refine .orE (Order.lt_succ_cases qSmall) ?_ ?_
  · let Δ := lt Q one :: Γ
    have hQ : Δ ⊢[PRAAx] Q ≐ zero := le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le Q)
    have h0 := exactDivision.wk.eqTrans ((congrMul (.eqRefl _) hQ).eqTrans (mul_zero H))
    exact .orI₁ (le_antisymm (le_congr (.eqRefl _) h0 (le_add_right e e)) (zero_le e))
  · let Δ := (Q ≐ one) :: Γ
    have hQ : Δ ⊢[PRAAx] Q ≐ one := Prf.hyp0
    exact .orI₂ (exactDivision.wk.eqTrans ((congrMul (.eqRefl _) hQ).eqTrans (Common.mul_one_right H)))

/-- A surviving raw exponent digit of the source packet is zero or a
half-turn after subtracting its nonzero-digit offset. -/
theorem unit_exponent (q o r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (hu : Γ ⊢[PRAAx] gcd r q ≐ one) (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) :
    let H := totientT q
    let e := monus (rawDigit (rawAt q o) H r) one
    Γ ⊢[PRAAx] e ≐ zero ⋎ e+e ≐ H := by
  let H := totientT q
  let T := entry (block q) o
  let d := rawDigit (rawAt q o) H r
  let e := monus d one
  have hH : Γ ⊢[PRAAx] H ≐ succ (pred H) := AnalyticNumberTheory.Order.phi_pos hq
  have hOrder : Γ ⊢[PRAAx] fstT T ≐ H :=
    (congrFst (block_entry q o ho)).eqTrans (fst_pair _ _)
  have digit := sourceDigit_read q o r ho hr
  have he : Γ ⊢[PRAAx] lt e H :=
    lt_congr (congrMonus digit (.eqRefl _)) hOrder
      (RetainedCharacterCycle.packet_exponent_lt q o r hq ho hr)
  have bit : Γ ⊢[PRAAx] nonzeroT d ≐ one :=
    (source_support_at q o r ho hr).eqTrans (eqb_of_eq hu)
  have squareEq : Γ ⊢[PRAAx] squareSourceDigit q o r ≐ succ (rem (e+e) H) :=
    (source_product_at q o r r ho hr hr).eqTrans (digitMul_units H d d bit bit)
  have bound : Γ ⊢[PRAAx] le (succ (rem (e+e) H)) one :=
    le_congr squareEq (.eqRefl _) (principal_square_at q o r hSquare hr)
  have h0 : Γ ⊢[PRAAx] rem (e+e) H ≐ zero :=
    le_antisymm (Order.le_of_lt_succ bound) (zero_le _)
  exact zero_or_half e H hH he h0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterDigits
