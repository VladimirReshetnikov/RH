import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealSignBits
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharClosure

/-! The signed table used by the reciprocal margin is computed directly
from the original generated character's retained exponent digits. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterTable

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula BFm)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count rawAt retained_validity block_entry subst_count)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonzeroT nonprincipalSyntax)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal unit_exponent)
open GeneratedRealSignBits (positive negative subst_positive subst_negative
  positive_congr negative_congr signs_zero signs_one signs_negative signs_complement signed_mul)
open ChangedLevelExponentPacketValidity (source_support_at sourceDigit_read source_product_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (q o r : PTm n) : PTm n := rawDigit (rawAt q o) (totientT q) r

ipra_subst digit [GeneratedExponentTables.subst_rawAt,subst_rawDigit,subst_totientT]

def positiveBody : PTm 2 := positive (digit (fstT (var 1)) (sndT (var 1)) (var 0))
def negativeBody : PTm 2 := negative (digit (fstT (var 1)) (sndT (var 1)) (var 0))

theorem positive_at (q o r : PTm n) :
    Γ ⊢[PRAAx] inst2 positiveBody r (pairT q o) ≐ positive (digit q o r) := by
  simp only [positiveBody,inst2,subst_positive,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (positive (digit (var 0) (var 1) (var 2)) : PTm 3)
    with [fst_pair q o,snd_pair q o,.eqRefl r] using [subst_positive,subst_digit]

theorem negative_at (q o r : PTm n) :
    Γ ⊢[PRAAx] inst2 negativeBody r (pairT q o) ≐ negative (digit q o r) := by
  simp only [negativeBody,inst2,subst_negative,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (negative (digit (var 0) (var 1) (var 2)) : PTm 3)
    with [fst_pair q o,snd_pair q o,.eqRefl r] using [subst_negative,subst_digit]

private theorem digit_nonzero_pos (d : PTm n) (h : Γ ⊢[PRAAx] neg (d ≐ zero)) :
    Γ ⊢[PRAAx] nonzeroT d ≐ one :=
  (congrMonus (.eqRefl _) (eqb_of_ne h)).eqTrans (monus_zero one)

theorem unit_of_live_digit (q o r : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (h : Γ ⊢[PRAAx] neg (digit q o r ≐ zero)) : Γ ⊢[PRAAx] gcd r q ≐ one :=
  Common.eq_of_eqb ((source_support_at q o r ho hr).eqSymm.eqTrans (digit_nonzero_pos _ h))

theorem exponent_bound (q o r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] lt (monus (digit q o r) one) (totientT q) :=
  lt_congr (congrMonus (sourceDigit_read q o r ho hr) (.eqRefl _))
    ((congrFst (block_entry q o ho)).eqTrans (fst_pair _ _))
    (RetainedCharacterCycle.packet_exponent_lt q o r hq ho hr)

theorem digit_exponent (q o r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (h : Γ ⊢[PRAAx] squarePrincipal q o) :
    let e := monus (digit q o r) one
    Γ ⊢[PRAAx] e ≐ zero ⋎ e+e ≐ totientT q := by
  refine .orE (eq_or_ne (digit q o r) zero) ?_ ?_
  · exact .orI₁ ((congrMonus Prf.hyp0 (.eqRefl one)).eqTrans (zero_monus one))
  · exact unit_exponent q o r hq.wk ho.wk hr.wk (unit_of_live_digit q o r ho.wk hr.wk Prf.hyp0) h.wk

private theorem mul_at (q o r s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q)
    (h : Γ ⊢[PRAAx] squarePrincipal q o) :
    let t := pairT q o
    Γ ⊢[PRAAx]
      (inst2 positiveBody (rem (r*s) q) t ≐
        inst2 positiveBody r t*inst2 positiveBody s t+inst2 negativeBody r t*inst2 negativeBody s t) ⋏
      (inst2 negativeBody (rem (r*s) q) t ≐
        inst2 positiveBody r t*inst2 negativeBody s t+inst2 negativeBody r t*inst2 positiveBody s t) := by
  let H := totientT q
  have sign := signed_mul H (digit q o r) (digit q o s) (AnalyticNumberTheory.Order.phi_pos hq)
    (exponent_bound q o r hq ho hr) (exponent_bound q o s hq ho hs)
    (digit_exponent q o r hq ho hr h) (digit_exponent q o s hq ho hs h)
  have native := source_product_at q o r s ho hr hs
  have readP (u : PTm n) := positive_at (Γ := Γ) q o u
  have readN (u : PTm n) := negative_at (Γ := Γ) q o u
  exact .andI ((readP _).eqTrans ((positive_congr native).eqTrans
    (sign.andE₁.eqTrans (congrAdd (congrMul (readP r).eqSymm (readP s).eqSymm)
      (congrMul (readN r).eqSymm (readN s).eqSymm)))))
    ((readN _).eqTrans ((negative_congr native).eqTrans
      (sign.andE₂.eqTrans (congrAdd (congrMul (readP r).eqSymm (readN s).eqSymm)
        (congrMul (readN r).eqSymm (readP s).eqSymm)))))

private theorem open_mul (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (h : Γ ⊢[PRAAx] squarePrincipal q o) :
    let Q := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) Q :: lt (var 1) Q :: (Γ.map Fm.shift).map Fm.shift
    let t := Syn.shift (Syn.shift (pairT q o))
    Δ ⊢[PRAAx]
      (inst2 positiveBody (rem (var 1*var 0) Q) t ≐
        inst2 positiveBody (var 1) t*inst2 positiveBody (var 0) t+
          inst2 negativeBody (var 1) t*inst2 negativeBody (var 0) t) ⋏
      (inst2 negativeBody (rem (var 1*var 0) Q) t ≐
        inst2 positiveBody (var 1) t*inst2 negativeBody (var 0) t+
          inst2 negativeBody (var 1) t*inst2 positiveBody (var 0) t) := by
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let Q := sh q
  let O := sh o
  let Δ := lt (var 0) Q :: lt (var 1) Q :: (Γ.map Fm.shift).map Fm.shift
  have hQ : Δ ⊢[PRAAx] Q ≐ succ (pred Q) := (Common.pos_shift (Common.pos_shift hq)).wk.wk
  have hO : Δ ⊢[PRAAx] lt O (count Q) := by
    simpa only [Δ,Q,O,sh,Syn.shift,Fm.shift,subst_lt,subst_count] using ho.shift.shift.wk.wk
  have hh : Δ ⊢[PRAAx] squarePrincipal Q O := by
    simpa only [Δ,Q,O,sh,Syn.shift,Fm.shift,subst_squarePrincipal] using h.shift.shift.wk.wk
  simpa only [Δ,Q,O,sh,Syn.shift,subst_pairT] using
    (mul_at (Γ := Δ) Q O (var 1) (var 0) hQ hO Prf.hyp1 Prf.hyp0 hh)

/-- Both coefficient multiplicativity formulas hold at the actual
generated ordinal. -/
theorem signed_multiplicative (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (h : Γ ⊢[PRAAx] squarePrincipal q o) :
    Γ ⊢[PRAAx] realCharMulP positiveBody negativeBody q (pairT q o) ⋏
      realCharMulM positiveBody negativeBody q (pairT q o) :=
  .andI (.allI (.allI (.impI (.impI (open_mul q o hq ho h).andE₁))))
    (.allI (.allI (.impI (.impI (open_mul q o hq ho h).andE₂))))

theorem signed_disjoint (q o : PTm n) : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
    le (inst2 positiveBody (var 0) (Syn.shift (pairT q o))+
      inst2 negativeBody (var 0) (Syn.shift (pairT q o))) one) := by
  refine .allI (.impI ?_)
  let Q := Syn.shift q
  let O := Syn.shift o
  let i : PTm (n+1) := var 0
  let Δ := lt i Q :: Γ.map Fm.shift
  have eq := (congrAdd (positive_at (Γ := Δ) Q O i) (negative_at Q O i)).eqTrans (signs_complement _)
  have bound : Δ ⊢[PRAAx] le (nonzeroT (digit Q O i)) one := Common.monus_le_self _ _
  simpa only [Δ,Q,O,i,Syn.shift,subst_pairT] using le_congr eq.eqSymm (.eqRefl _) bound

theorem digit_zero_of_nonunit (q o r : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (hu : Γ ⊢[PRAAx] neg (gcd r q ≐ one)) : Γ ⊢[PRAAx] digit q o r ≐ zero := by
  refine .orE (eq_or_ne (digit q o r) zero) Prf.hyp0 ?_
  exact .botE _ (.impE hu.wk (unit_of_live_digit q o r ho.wk hr.wk Prf.hyp0))

private theorem unit_carry_at (q o r : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    let t := pairT q o
    let u := inst2 gaUnitB r q
    Γ ⊢[PRAAx] (inst2 positiveBody r t ≐ u*inst2 positiveBody r t) ⋏
      (inst2 negativeBody r t ≐ u*inst2 negativeBody r t) := by
  let t := pairT q o
  let u := inst2 gaUnitB r q
  refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
  · let Δ := (gcd r q ≐ one) :: Γ
    have eq : Δ ⊢[PRAAx] u ≐ one := by rw [show u = _ from inst2_gaUnitB r q]; exact eqb_of_eq Prf.hyp0
    exact .andI (((congrMul eq (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
      (((congrMul eq (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
  · let Δ := neg (gcd r q ≐ one) :: Γ
    have digit0 := digit_zero_of_nonunit (Γ := Δ) q o r ho.wk hr.wk Prf.hyp0
    have tags := signs_zero digit0
    have p0 := (positive_at (Γ := Δ) q o r).eqTrans tags.andE₁
    have m0 := (negative_at (Γ := Δ) q o r).eqTrans tags.andE₂
    exact .andI (p0.eqTrans (((congrMul (.eqRefl _) p0).eqTrans (mul_zero _)).eqSymm))
      (m0.eqTrans (((congrMul (.eqRefl _) m0).eqTrans (mul_zero _)).eqSymm))

private abbrev carriesUnits (χ : PTm 2) (q t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    inst2 χ (var 0) (Syn.shift t) ≐ inst2 gaUnitB (var 0) (Syn.shift q)*inst2 χ (var 0) (Syn.shift t))

theorem signed_carries_units (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] carriesUnits positiveBody q (pairT q o) ⋏ carriesUnits negativeBody q (pairT q o) := by
  let Q := Syn.shift q
  let O := Syn.shift o
  let i : PTm (n+1) := var 0
  let Δ := lt i Q :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] lt O (count Q) := by
    simpa only [Δ,Q,O,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have carry := unit_carry_at (Γ := Δ) Q O i h Prf.hyp0
  exact .andI (.allI (.impI (by simpa only [Δ,Q,O,i,Syn.shift,subst_pairT] using carry.andE₁)))
    (.allI (.impI (by simpa only [Δ,Q,O,i,Syn.shift,subst_pairT] using carry.andE₂)))

theorem signed_identity (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] (inst2 positiveBody (rem one q) (pairT q o) ≐ one) ⋏
      (inst2 negativeBody (rem one q) (pairT q o) ≐ zero) := by
  have d : Γ ⊢[PRAAx] digit q o (rem one q) ≐ one := (retained_validity q o ho).andE₁
  have signs := signs_one d
  exact .andI ((positive_at q o (rem one q)).eqTrans signs.andE₁)
    ((negative_at q o (rem one q)).eqTrans signs.andE₂)

theorem signed_negative_unit (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let u := RetainedCharacterCycle.unitIndex q o
    Γ ⊢[PRAAx] lt u q ⋏ gcd u q ≐ one ⋏
      (inst2 positiveBody u (pairT q o) ≐ zero) ⋏ (inst2 negativeBody u (pairT q o) ≐ one) := by
  let u := RetainedCharacterCycle.unitIndex q o
  have witness := RetainedCharacterCycle.unitIndex_spec q o ho
  have d : Γ ⊢[PRAAx] lt one (digit q o u) := witness.andE₂.andE₁
  have n1 : Γ ⊢[PRAAx] neg (digit q o u ≐ one) := Order.ne_symm (Common.ne_of_lt d)
  have n0 : Γ ⊢[PRAAx] neg (digit q o u ≐ zero) :=
    Order.ne_symm (Common.ne_of_lt (lt_of_le_of_lt (zero_le one) d))
  have tags := signs_negative n0 n1
  exact .andI witness.andE₁ (.andI witness.andE₂.andE₂ (.andI
    ((positive_at q o u).eqTrans tags.andE₁) ((negative_at q o u).eqTrans tags.andE₂)))

/-- The generated list cannot contain a nonprincipal packet at modulus one. -/
theorem modulus_two_le (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) : Γ ⊢[PRAAx] le two q := by
  refine .orE (lt_or_le q two) ?_ Prf.hyp0
  let Δ := lt q two :: Γ
  refine .orE (Order.lt_succ_cases (Γ := Δ) Prf.hyp0) ?_ ?_
  · exact le_lt_absurd _ (Common.one_le_of_pos hq.wk.wk) Prf.hyp0
  · let Δ' := (q ≐ one) :: Δ
    let u := RetainedCharacterCycle.unitIndex q o
    have witness := RetainedCharacterCycle.unitIndex_spec (Γ := Δ') q o ho.wk.wk
    have u0 : Δ' ⊢[PRAAx] u ≐ zero :=
      le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl u) Prf.hyp0 witness.andE₁)) (zero_le u)
    have q1 : Δ' ⊢[PRAAx] q ≐ one := Prf.hyp0
    have remOne : Δ' ⊢[PRAAx] rem one q ≐ zero :=
      (div_mod_unique_at hq.wk.wk
        ((q1.eqSymm.eqTrans (Common.mul_one_right q).eqSymm).eqTrans (add_zero _).eqSymm)
        (Order.zero_lt_of_eq_succ hq.wk.wk)).andE₂
    have identity : Δ' ⊢[PRAAx] digit q o (rem one q) ≐ one := (retained_validity q o ho.wk.wk).andE₁
    have read : Δ' ⊢[PRAAx] digit q o u ≐ digit q o (rem one q) := by
      ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, u0.eqTrans remOne.eqSymm]
        using [subst_digit]
    exact lt_irrefl one _ (lt_congr (.eqRefl _) (read.eqTrans identity) witness.andE₂.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterTable
