import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacketReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData

/-! At the original prime class seven modulo eight, the quadratic twist
reverses the parity of the selected primitive inducing character. The
finite theta mode reads its parity from the actual exponent digit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPrimitiveParity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_monus holds_lt)
open StandardEuclideanReading (eval_eqb)
open RawExponentTableProgram (read_rawDigit read_totientT)
open RawCharacterVerifier (digits digits_le)
open RawCharacterCoverage (matches_iff_digit_value)
open CharacterExponentValidity (digitValue digitValue_inj digitValue_one)
open GeneratedExponentTables (count rawAt)
open RetainedPrimitivePacket (conductor primitiveOrdinal)
open RetainedPrimitivePacketReading
  (PacketMatches packet_matches_iff selected_matches_primitiveCharacter selected_induces_holds)
open TwistThetaRetainedPrimitiveData (thetaParity)
open DirichletCharacter

variable {n : ℕ}

private theorem transport_neg_one {M N : ℕ} (h : M = N) (ψ : DirichletCharacter ℂ N) :
    (show DirichletCharacter ℂ M from h.symm ▸ ψ) (-1) = ψ (-1) := by
  subst M
  rfl

theorem theta_parity_read (Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue Q e)] (ht : termValue target e < termValue (count Q) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hχ : χ ≠ 1) (hm : PacketMatches Q target e χ) :
    χ.primitiveCharacter (-1) = -(-1 : ℂ) ^ termValue (thetaParity Q target) e := by
  let q := conductor Q target
  let o := primitiveOrdinal Q target
  let m := termValue q e
  let r := m-1
  obtain ⟨hcond, hPacket⟩ := selected_matches_primitiveCharacter Q target e ht χ hχ hm
  change m = χ.conductor at hcond
  let ψ : DirichletCharacter ℂ m := hcond.symm ▸ χ.primitiveCharacter
  have hmpos : 0 < m := by rw [hcond]; exact Nat.pos_of_ne_zero χ.conductor_ne_zero
  letI : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨_, _, hOrd, _⟩ := selected_induces_holds Q target e ht
  have ho := (holds_lt _ _ _).1 hOrd
  have hr : r < m := Nat.sub_lt hmpos Nat.one_pos
  have hneg : (r : ZMod m) = -1 := by
    have hc : (r : ZMod m) + 1 = 0 := by
      have hr₁ : r.succ = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hmpos)
      rw [← Nat.cast_succ, hr₁]
      exact ZMod.natCast_self m
    calc
      (r : ZMod m) = ((r : ZMod m)+1)-1 := by simp
      _ = -1 := by rw [hc, zero_sub]
  let h := termValue (RawExponentTableProgram.totientT q) e
  let d := digits (termValue (rawAt q o) e) h r
  have htot : 0 < h := by
    rw [show h = m.totient from read_totientT q e hmpos]
    exact Nat.totient_pos.2 hmpos
  have hv : ψ (-1) = digitValue h d := by
    rw [← hneg]
    exact (matches_iff_digit_value _ _ _ _ ψ).1 ((packet_matches_iff q o e ho ψ).1 hPacket) r hr
  have hb : termValue (thetaParity Q target) e = if d = 1 then 1 else 0 := by
    unfold thetaParity
    rw [eval_eqb, read_rawDigit, eval_monus]
    rfl
  rw [← transport_neg_one hcond χ.primitiveCharacter, hb]
  change ψ (-1) = -(-1 : ℂ) ^ (if d = 1 then 1 else 0)
  split_ifs with hd
  · rw [hv, hd, digitValue_one]
    simp
  · have hne : ψ (-1) ≠ 1 := by
      intro eq
      apply hd
      exact digitValue_inj htot (digits_le _ _ _) htot (hv.symm.trans (eq.trans (digitValue_one _).symm))
    have odd : ψ.Odd := ψ.even_or_odd.resolve_left hne
    simpa [DirichletCharacter.Odd] using odd

#print axioms theta_parity_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPrimitiveParity
