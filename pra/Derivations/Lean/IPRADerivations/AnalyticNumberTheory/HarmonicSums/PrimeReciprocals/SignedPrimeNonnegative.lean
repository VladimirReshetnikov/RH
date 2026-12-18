import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDifference

/-! # Pay the difference allowance in units of the target dimension

A signed program can represent nonnegative charges by subtracting
two large entries. First replace its values by their positive parts.
This preserves the upper estimate at every prime, and permits the
allowance to depend only on the total finite price.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.SumTactics (inst2_monus inst2_zero)
open PolynomialBisection (zle_refl)
open Primes (prime)
open Products (fact)
open RationalPrimeValuation (value)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open GRH.TerminalGainWeight (column size size_add size_neg unsigned_nat)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {q M L N v : PTm 1} {a ζ H : ZT 1}

theorem allowance_of_size (hc : Γ ⊢[PRAAx] le one s.c) (hv : Γ ⊢[PRAAx] le one v)
    (mesh : Γ ⊢[PRAAx] le (two*size A s.N (var 0)) M)
    (hb : Γ ⊢[PRAAx] le (two*size B s.N (var 0)) (s.c*M*v)) :
    Γ ⊢[PRAAx] allowance s (B + -A) one M (s.U*s.F*v) := by
  unfold allowance
  ipra_rw [size_add B (-A) _ _,size_neg A _ _]
  apply Common.mul_cancel_le (c := two) (le_succ_self one)
  ipra_le 𝔞 (s.U*s.F)*(sl mesh+sl hb+𝔞 M*sl hv+𝔞 (M*v)*sl hc)

def positive (B : ZB) := ZB.ofNat (monus B.pos B.neg)

theorem positive_le (nonneg : Γ ⊢[PRAAx] primeMajorant (ZB.ofNat zero) B N) :
    Γ ⊢[PRAAx] primeMajorant (positive B) B N := by
  unfold primeMajorant
  ipra_enter [hi,hp]
  have h := (nonneg.allOpen.wk.wk.impE hi).impE hp
  simp only [zle,ZB.val,ZB.ofNat,inst2_zero] at h
  have lo := le_congr (zero_add _) (add_zero _) h
  simp only [zle,positive,ZB.ofNat,ZB.val,inst2_zero,inst2_monus]
  ipra_le! with [eq_add_of_le lo]

theorem le_positive (B : ZB) (N : PTm 1) :
    Γ ⊢[PRAAx] primeMajorant B (positive B) N := by
  unfold primeMajorant
  ipra_enter [_hi,_hp]
  simp only [zle,positive,ZB.ofNat,ZB.val,inst2_zero,inst2_monus]
  exact le_congr (add_zero _).eqSymm (add_comm _ _) (Common.le_add_monus _ _)

theorem transfer_nonnegative (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hc : Γ ⊢[PRAAx] le one s.c) (hv : Γ ⊢[PRAAx] le one v)
    (mesh : Γ ⊢[PRAAx] le (two*size A s.N (var 0)) M)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) s.N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
      zle (A.val (var 0) (var 1))
        (B.val (var 0) (var 1)+ZT.ofNat (Syn.shift s.c)*value (var 0) (Syn.shift q))))
    (nonneg : Γ ⊢[PRAAx] primeMajorant (ZB.ofNat zero) B s.N)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat (num 4)*total s B) (ZT.ofNat (s.c*M*s.F*v)))
    (price : Γ ⊢[PRAAx] bound s (a+ζ) B H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat (s.U*s.F*v)) := by
  have hi := positive_le nonneg
  have cost : Γ ⊢[PRAAx] zle (total s (positive B)) (total s B) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ hi
  apply transfer_difference (B := positive B) hw hf hd hm hl arch cover
  · ipra_enter [hp,hq]
    have old := (h.allOpen.wk.wk.impE hp).impE hq
    have below := ((le_positive (Γ := Γ) B s.N).allOpen.wk.wk.impE hp).impE hq
    simp only [Syn.shift] at old
    ipra_zle zsl old + zsl below
  · apply allowance_of_mesh (B := positive B) hw hf hm hl hc mesh (unsigned_nat _ _ _)
    · ipra_le! with [hv]
    ipra_zle 𝔞 s.U*zsl budget + 𝔞 (num 4*s.U)*zsl cost
  exact of_primes hw price (zle_refl _) hi (zle_refl _)

#print axioms allowance_of_size
#print axioms positive_le
#print axioms le_positive
#print axioms transfer_nonnegative

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
