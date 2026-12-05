import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith

/-! Compute and verify the exact exponent packet for the square of a
generated character when the square has a nonprincipal witness. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquare

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula BFm)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open RawExponentTableProgram (rawDigit rawBound totientT subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonzeroT digitMulT validitySyntax identitySyntax supportSyntax productSyntax nonprincipalSyntax)
open GeneratedExponentTables (count subst_count rawAt subst_rawAt retention_reflects indexOfRaw indexOfRaw_lookup retained_validity)
open ChangedLevelExponentPacketValidity (source_support_at source_product_at)
open ChangedLevelUnitProducts (unit_rem_product)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The residue at which the original character reads the squared value. -/
def squareResidue (q r : PTm n) : PTm n := rem (r*r) q

ipra_subst squareResidue [subst_ap2,PTm.subst_mul]

/-- The actual source digit of the squared character. -/
def squareSourceDigit (q i r : PTm n) : PTm n :=
  rawDigit (rawAt q i) (totientT q) (squareResidue q r)

ipra_subst squareSourceDigit [subst_rawDigit,subst_rawAt,subst_totientT,subst_squareResidue]

private def squareBody : PTm 2 :=
  squareSourceDigit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem square_body_at (q i r : PTm n) :
    Γ ⊢[PRAAx] inst2 squareBody r (pairT q i) ≐ squareSourceDigit q i r := by
  simp only [squareBody,inst2,subst_squareSourceDigit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (squareSourceDigit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair q i,snd_pair q i,.eqRefl _]

/-- A radix word for the squared residues, in the original modulus and totient. -/
def squareRaw (q i : PTm n) : PTm n := packed squareBody q (pairT q i) (succ (totientT q))

ipra_subst squareRaw [subst_packed,subst_pairT,subst_totientT,PTm.subst_succ]

private theorem square_digits_bounded (q i : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 squareBody (var 0) (Syn.shift (pairT q i))) (Syn.shift (succ (totientT q)))) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,subst_totientT,PTm.subst_succ]
  let q' := Syn.shift q
  let i' := Syn.shift i
  let r : PTm (n+1) := var 0
  exact lt_congr (square_body_at q' i' r).eqSymm (.eqRefl _)
    (rem_lt' ((congrSucc (pred_succ (totientT q'))).eqSymm) _)

theorem square_raw_bound (q i : PTm n) :
    Γ ⊢[PRAAx] lt (squareRaw q i) (rawBound q (totientT q)) :=
  packed_lt squareBody q (pairT q i) (succ (totientT q)) (square_digits_bounded q i)

/-- Decode a live digit of the square word. -/
theorem square_raw_digit (q i r : PTm n) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] rawDigit (squareRaw q i) (totientT q) r ≐ squareSourceDigit q i r :=
  (packed_digit squareBody q (pairT q i) (succ (totientT q)) r (square_digits_bounded q i) hr).eqTrans
    (square_body_at q i r)

private theorem identity_residue (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] squareResidue q (rem one q) ≐ rem one q :=
  (rem_mul_rems one one hq).eqSymm.eqTrans (congrAp2 remF (one_mul one) (.eqRefl _))

private theorem product_residue (q r s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] squareResidue q (rem (r*s) q) ≐ rem (squareResidue q r*squareResidue q s) q :=
  (rem_mul_rems (r*s) (r*s) hq).eqSymm.eqTrans
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (r*s)*(r*s) ≐ (r*r)*(s*s)) (.eqRefl q)).eqTrans
      (rem_mul_rems (r*r) (s*s) hq))

private theorem unit_bit (q r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] eqb (gcd (squareResidue q r) q) one ≐ eqb (gcd r q) one := by
  have hu := unit_rem_product r r hq
  refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
  · have sq := Prf.impE hu.andE₂.wk (.andI Prf.hyp0 Prf.hyp0)
    exact (eqb_of_eq sq).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have off : (neg (gcd r q ≐ one)) :: Γ ⊢[PRAAx] neg (gcd (squareResidue q r) q ≐ one) :=
      .impI (.impE Prf.hyp1 (Prf.impE hu.andE₁.wk.wk Prf.hyp0).andE₁)
    exact (eqb_of_ne off).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private theorem source_digit_congr (q i : PTm n) {r s : PTm n}
    (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rawDigit (rawAt q i) (totientT q) r ≐ rawDigit (rawAt q i) (totientT q) s := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _,.eqRefl _,h]

private theorem mul_digits_congr (h : PTm n) {a a' b b' : PTm n}
    (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT h a b ≐ digitMulT h a' b' := by
  ipra_congr (digitMulT (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl h,h₁,h₂] using [digitMulT,nonzeroT,subst_eqb,PTm.subst_monus,PTm.subst_add,
      PTm.subst_mul,subst_ap2,one,PTm.subst_zero,PTm.subst_succ]

private theorem square_identity (q i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] formula (identitySyntax (squareRaw q i) q (totientT q)) := by
  exact (square_raw_digit q i (rem one q) (rem_lt' hq one)).eqTrans
    ((source_digit_congr q i (identity_residue q hq)).eqTrans (retained_validity q i hi).andE₁)

private theorem square_support_at (q i r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (rawDigit (squareRaw q i) (totientT q) r) ≐ eqb (gcd r q) one := by
  have read := square_raw_digit q i r hr
  have bit := congrMonus (.eqRefl one) (Common.congrEqb read (.eqRefl zero))
  exact bit.eqTrans ((source_support_at q i (squareResidue q r) hi (rem_lt' hq (r*r))).eqTrans
    (unit_bit q r hq))

private theorem square_support (q i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] formula (.all q (supportSyntax (squareRaw q i) q (totientT q))) := by
  refine .allI (.impI ?_)
  let L := lt (var 0) (Syn.shift q)
  have hq' := (Common.pos_shift hq).wk (ψ := L)
  have hi' : L :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (count (Syn.shift q)) := by
    simpa only [Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := L)
  simpa only [L,formula,supportSyntax,Syn.shift,subst_squareRaw,subst_totientT] using
    square_support_at (Syn.shift q) (Syn.shift i) (var 0) hq' hi' Prf.hyp0

private theorem square_product_at (q i r s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    let f := rawDigit (squareRaw q i) (totientT q)
    Γ ⊢[PRAAx] f (rem (r*s) q) ≐ digitMulT (totientT q) (f r) (f s) := by
  have e := source_digit_congr q i (product_residue q r s hq)
  have sr := rem_lt' hq (r*r)
  have ss := rem_lt' hq (s*s)
  have mult := source_product_at q i (squareResidue q r) (squareResidue q s) hi sr ss
  exact (square_raw_digit q i (rem (r*s) q) (rem_lt' hq (r*s))).eqTrans
    (e.eqTrans (mult.eqTrans (mul_digits_congr (totientT q)
      (square_raw_digit q i r hr).eqSymm (square_raw_digit q i s hs).eqSymm)))

private theorem square_product (q i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax (squareRaw q i) q (totientT q)))) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A := lt (var 0) (Syn.shift q)
  let B := lt (var 0) (Syn.shift (Syn.shift q))
  let q' := Syn.shift (Syn.shift q)
  let i' := Syn.shift (Syn.shift i)
  have hq' := (Common.pos_shift ((Common.pos_shift hq).wk (ψ := A))).wk (ψ := B)
  have hi₁ : A :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (count (Syn.shift q)) := by
    simpa only [Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := A)
  have hi₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt i' (count q') := by
    simpa only [q',i',Syn.shift,subst_count] using (Order.shift_lt hi₁).wk (ψ := B)
  have hr₁ : A :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift q) := Prf.hyp0
  have hr₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt (var 1) q' := by
    have h₁ : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := rfl
    simpa only [q',Syn.shift,Syn.subst_var,h₁] using (Order.shift_lt hr₁).wk (ψ := B)
  have hs₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt (var 0) q' := Prf.hyp0
  simpa only [A,B,q',i',productSyntax,formula,Syn.shift,subst_squareRaw,subst_totientT] using
    square_product_at q' i' (var 1) (var 0) hq' hi₂ hr₂ hs₂

/-- A literal witness that the square is nonprincipal suffices for all
tests in the original generated-character enumerator. -/
theorem square_validity (q i r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q i r)) :
    Γ ⊢[PRAAx] formula (validitySyntax (squareRaw q i) q (totientT q)) := by
  refine .andI (square_identity q i hq hi) (.andI (square_support q i hq hi)
    (.andI (square_product q i hq hi) (.exI r ?_)))
  have nonprincip := lt_congr (.eqRefl _) (square_raw_digit q i r hr).eqSymm hw
  simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero,lt,le] using Prf.andI hr nonprincip

/-- Rank of the computed square code in the same generated list. -/
def squareIndex (q i : PTm n) : PTm n := indexOfRaw q (squareRaw q i)

theorem square_index_lookup (q i r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) (hr : Γ ⊢[PRAAx] lt r q)
    (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q i r)) :
    Γ ⊢[PRAAx] lt (squareIndex q i) (count q) ⋏ rawAt q (squareIndex q i) ≐ squareRaw q i :=
  indexOfRaw_lookup q (squareRaw q i) (square_raw_bound q i)
    (.iffMpr (retention_reflects q (squareRaw q i)) (square_validity q i r hq hi hr hw))

/-- Read back the actual retained square digit as the product of the two
identical original digits. -/
theorem retained_square_digit (q i r s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hi : Γ ⊢[PRAAx] lt i (count q)) (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q)
    (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q i r)) :
    let M := totientT q
    let d := rawDigit (rawAt q i) M s
    Γ ⊢[PRAAx] rawDigit (rawAt q (squareIndex q i)) M s ≐ digitMulT M d d := by
  have idx := (square_index_lookup q i r hq hi hr hw).andE₂
  have read : Γ ⊢[PRAAx] rawDigit (rawAt q (squareIndex q i)) (totientT q) s ≐
      rawDigit (squareRaw q i) (totientT q) s := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [idx,.eqRefl _,.eqRefl _]
  exact read.eqTrans ((square_raw_digit q i s hs).eqTrans (source_product_at q i s s hi hs hs))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquare
