import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealCharacterLevel
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelReflexivity
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelCharacterSamples

/-! With no additional prime factors, descent preserves the exact
character samples and the original weighted prefixes. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (gcd_remainder_left pos_of_cop)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ChangedLevelCharacterSamples (sample subst_sample induced_sample table_sample_at)
open ChangedLevelReflexivity (changed_index_self)
open ChangedLevelUnitProducts (unit_project)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData rawFiniteValue)
open CorrectedCharacterWeightedTail (body)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (block count subst_block subst_count)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open PrimeWindowPeriodicCharacter (quotient_divides)
open PrimeWindowRealCharacterLevel (induced_ordinal)
open PrimeWindowRealDescendedPacket (lowOrdinal ordinal_lookup subst_lowOrdinal)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- The literal character support bit is identical at the two levels. -/
theorem support_bit (M k x : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] eqb (gcd x (pw M k)) one ≐ eqb (gcd x (M*M)) one := by
  let P := pw M k
  let Q := M*M
  have hM' := le_of_lt hM
  have hQ2 : Γ ⊢[PRAAx] le two Q :=
    le_trans hM (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M hM'))
  have hQ := Common.pos_of_two_le hQ2
  have hdiv := quotient_divides M k hM' hk
  refine .orE (eq_or_ne (gcd x Q) one) ?_ ?_
  · let Δ := (gcd x Q ≐ one)::Γ
    have hn : Δ ⊢[PRAAx] gcd x Q ≐ one := Prf.hyp0
    have hi := coprime_pow (pos_of_cop hQ2.wk hn) (cop_left (Common.pos_of_two_le hM.wk) hn) k
    exact (eqb_of_eq hi).eqTrans (eqb_of_eq hn).eqSymm
  · let Δ := neg (gcd x Q ≐ one)::Γ
    have hn : Δ ⊢[PRAAx] neg (gcd x Q ≐ one) := Prf.hyp0
    have hp : Δ ⊢[PRAAx] neg (gcd x P ≐ one) :=
      .impI (.impE hn.wk ((gcd_remainder_left hQ.wk.wk x).eqSymm.eqTrans (unit_project hQ.wk.wk hdiv.wk.wk Prf.hyp0)))
    exact (eqb_of_ne hp).eqTrans (eqb_of_ne hn).eqSymm

/-- Every exact original character sample is the exact fixed-level
sample, at every row and phase precision. -/
theorem sample_at (M k o p x : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] sample (pw M k) o p x ≐ sample (M*M) (lowOrdinal M k o) p x := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let Y := sample Q j p x
  have hM' := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le hM' k)
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have hdiv := quotient_divides M k hM' hk
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have high := induced_sample Q P j p x hQ hP hdiv live
  have low := induced_sample Q Q j p x hQ hQ (dvd_self' hQ) live
  have highEq : Γ ⊢[PRAAx] sample P o p x ≐ sample P (ChangedLevelExponentPacket.changedIndex Q P j) p x := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl P,(induced_ordinal M k o hM h4 hk ho h).eqSymm,.eqRefl p,.eqRefl x] using [subst_sample]
  have lowEq : Γ ⊢[PRAAx] sample Q (ChangedLevelExponentPacket.changedIndex Q Q j) p x ≐ Y := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q,changed_index_self Q j hQ live,.eqRefl p,.eqRefl x] using [subst_sample]
  have b := support_bit M k x hM hk
  have mask : Γ ⊢[PRAAx] sel (eqb (gcd x P) one) Y qzero ≐ sel (eqb (gcd x Q) one) Y qzero :=
    congrAdd (congrMul b (.eqRefl Y)) (congrMul (congrMonus (.eqRefl _) b) (.eqRefl _))
  exact highEq.eqTrans (high.eqTrans (mask.eqTrans (low.eqSymm.eqTrans lowEq)))

private def parameters (q o c K p a b u v D : PTm n) :=
  let T := entry (block q) o
  tableData (valueTable (sndT T) q (fstT T) c) q K p a b u v D

ipra_subst parameters [subst_tableData,subst_valueTable,subst_entry,subst_block,subst_fstT,subst_sndT]

private theorem row_eq (M k o c K p a b u v D i : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] inst2 body i (parameters (pw M k) o c K p a b u v D) ≐
      inst2 body i (parameters (M*M) (lowOrdinal M k o) c K p a b u v D) := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let N := succ i
  let T := entry (block P) o
  let U := entry (block Q) j
  let A := valueTable (sndT T) P (fstT T) c
  let B := valueTable (sndT U) Q (fstT U) c
  have hM' := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le hM' k)
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have value : Γ ⊢[PRAAx] entry A (rem N P) ≐ entry B (rem N Q) :=
    (table_sample_at P o c N hP).eqTrans ((sample_at M k o c N hM h4 hk ho h).eqTrans
      (table_sample_at Q j c N hQ).eqSymm)
  exact (body_at A P K p a b u v D i).eqTrans
    ((qmul_congr value (.eqRefl _)).eqTrans (body_at B Q K p a b u v D i).eqSymm)

/-- All weights and observation clocks can be kept literally unchanged
across the conductor reduction in any finite original prefix. -/
theorem prefix_eq (M k o N c K p a b u v D : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] shortPrefix N (pw M k) o c K p a b u v D ≐
      shortPrefix N (M*M) (lowOrdinal M k o) c K p a b u v D := by
  refine GaussianRationalFiniteSum.sum_congr_bounded body body N (parameters (pw M k) o c K p a b u v D)
    (parameters (M*M) (lowOrdinal M k o) c K p a b u v D) ?_
  unfold termsEqual
  ipra_enter [hi] with [hM,h4,hk,ho,h] using
    [subst_parameters,subst_lowOrdinal,subst_count,subst_squarePrincipal,subst_ap2,PTm.subst_mul,
      PTm.subst_succ,PTm.subst_zero,dvd]
  exact row_eq (Syn.shift M) (Syn.shift k) (Syn.shift o) (Syn.shift c) (Syn.shift K) (Syn.shift p)
    (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift D) (var 0) hM h4 hk ho h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterSamples
