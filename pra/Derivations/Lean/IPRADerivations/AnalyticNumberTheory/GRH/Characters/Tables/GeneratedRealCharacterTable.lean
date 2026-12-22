import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealSignBits
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.RealCharClosure

/-! The signed table used by the reciprocal margin is computed directly
from the original generated character's retained exponent digits. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterTable

open_ipra
open GeneratedExponentTables (count rawAt retained_validity block_entry subst_count)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonzeroT)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal unit_exponent)
open GeneratedRealSignBits (positive negative subst_positive subst_negative
  positive_congr negative_congr signs_one signs_negative signs_complement signed_mul)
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
  ipra_rcases eq_or_ne (digit q o r) zero as h0 | hne with *
  · exact .orI₁ ((congrMonus h0 (.eqRefl one)).eqTrans (zero_monus one))
  · exact unit_exponent q o r hq ho hr (unit_of_live_digit q o r ho hr hne) h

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
  ipra_wk [hQ := hq, hO := ho, hh := h] using [subst_count, subst_squarePrincipal]
  simpa only [Q, O, sh, Syn.shift, subst_pairT] using mul_at Q O (var 1) (var 0) hQ hO Prf.hyp1 Prf.hyp0 hh

/-- Both coefficient multiplicativity formulas hold at the actual
generated ordinal. -/
theorem signed_multiplicative (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (h : Γ ⊢[PRAAx] squarePrincipal q o) :
    Γ ⊢[PRAAx] realCharMulP positiveBody negativeBody q (pairT q o) ⋏
      realCharMulM positiveBody negativeBody q (pairT q o) :=
  .andI (.allI (.allI (.impI (.impI (open_mul q o hq ho h).andE₁))))
    (.allI (.allI (.impI (.impI (open_mul q o hq ho h).andE₂))))

private theorem signed_sum_at (q o r : PTm n) :
    Γ ⊢[PRAAx] inst2 positiveBody r (pairT q o) + inst2 negativeBody r (pairT q o) ≐ nonzeroT (digit q o r) :=
  (congrAdd (positive_at q o r) (negative_at q o r)).eqTrans (signs_complement _)

/-- On a retained row the two sign bits partition the units. -/
theorem signed_unit_partition (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      (inst2 positiveBody (var 0) (Syn.shift (pairT q o)) +
        inst2 negativeBody (var 0) (Syn.shift (pairT q o)) ≐ eqb (gcd (var 0) (Syn.shift q)) one)) := by
  ipra_enter [hi] with [ho] using [subst_pairT, subst_count]
  exact (signed_sum_at (Syn.shift q) (Syn.shift o) (var 0)).eqTrans
    (source_support_at (Syn.shift q) (Syn.shift o) (var 0) ho hi)

theorem signed_disjoint (q o : PTm n) : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
    le (inst2 positiveBody (var 0) (Syn.shift (pairT q o))+
      inst2 negativeBody (var 0) (Syn.shift (pairT q o))) one) := by
  ipra_enter [hi] using [subst_pairT]
  exact le_congr (signed_sum_at (Syn.shift q) (Syn.shift o) (var 0)).eqSymm
    (.eqRefl _) (Common.monus_le_self _ _)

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
  have row := (signed_sum_at q o r).eqTrans (source_support_at q o r ho hr)
  dsimp only
  rw [inst2_gaUnitB]
  ipra_rcases Common.eqb_zero_or_one (gcd r q) one as h0 | h1 with [row]
  · have z := row.eqTrans h0
    exact .andI ((Common.add_eq_zero_left z).eqTrans (mul_eq_zero_of_left h0).eqSymm)
      ((Common.add_eq_zero_right z).eqTrans (mul_eq_zero_of_left h0).eqSymm)
  · exact .andI (mul_eq_of_left_one h1).eqSymm (mul_eq_of_left_one h1).eqSymm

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
  ipra_rcases lt_or_le q two as hlt | hge with *
  · ipra_rcases Order.lt_succ_cases hlt as hlt1 | q1 with *
    · exact le_lt_absurd _ (by ipra_pos [hq]) hlt1
    · let Δ' := (q ≐ one) :: lt q two :: Γ
      let u := RetainedCharacterCycle.unitIndex q o
      have witness := RetainedCharacterCycle.unitIndex_spec q o ho
      have u0 := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl u) q1 witness.andE₁)) (zero_le u)
      have remOne := (div_mod_unique_at hq
        ((q1.eqSymm.eqTrans (Common.mul_one_right q).eqSymm).eqTrans (add_zero _).eqSymm)
        (Order.zero_lt_of_eq_succ hq)).andE₂
      have identity := (retained_validity q o ho).andE₁
      have read : Δ' ⊢[PRAAx] digit q o u ≐ digit q o (rem one q) := by
        ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, u0.eqTrans remOne.eqSymm]
          using [subst_digit]
      exact lt_irrefl one _ (lt_congr (.eqRefl _) (read.eqTrans identity) witness.andE₂.andE₁)
  · exact hge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterTable
