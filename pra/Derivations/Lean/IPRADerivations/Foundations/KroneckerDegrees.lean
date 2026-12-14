import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SumLemmas

/-! # Recovering the total degree of a Kronecker exponent

A word of degree k decodes to digits summing to k and re-encodes
exactly. The second condition rules out high digits outside the
prescribed number of variables. Addition is exact as long as the
sum of the two total degrees is smaller than the radix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.KroneckerDegrees

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (totalDegree substitutedExponent substituted_exponent_bound substituted_exponent_digit
    zero_counts_exponent zero_counts_total_degree merge_counts_total_degree merge_counts_exponent)
open private degreeBody degree_body_at exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def digitBody : PTm 2 := dg (fstT (var 1)) (var 0) (sndT (var 1))

/-- Read the first N multiplicity digits of a numerical degree. -/
def decode (b e N : PTm n) : PTm n := sequence digitBody N (pairT b e)

ipra_subst decode [subst_sequence, subst_pairT]

theorem decode_at (b e N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (decode b e N) i ≐ dg b i e := by
  refine (sequence_decode digitBody hi).eqTrans ?_
  simp only [digitBody, inst2, dg, pw, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (dg (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair b e, .eqRefl i, snd_pair b e] using [dg, pw, subst_ap2, subst_pairT]

def word (T U e k : PTm n) :=
  let A := decode (succ T) e U
  substitutedExponent A (succ T) U ≐ e ⋏ totalDegree A U ≐ k
ipra_subst word [substitutedExponent,totalDegree,subst_decode]

theorem word_digit (A T U i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A U) T)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (decode (succ T) (substitutedExponent A (succ T) U) U) i ≐ entry A i :=
  (decode_at _ _ _ _ hi).eqTrans (substituted_exponent_digit _ _ _ _ h hi)

theorem word_of_counts (A T U e k : PTm n)
    (address : Γ ⊢[PRAAx] substitutedExponent A (succ T) U ≐ e)
    (degree : Γ ⊢[PRAAx] totalDegree A U ≐ k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] word T U e k := by
  have h := le_congr degree.eqSymm (.eqRefl _) room
  ipra_rw [address.eqSymm,degree.eqSymm] using [subst_word]
  refine .andI ?_ ?_
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [h] using [subst_pairT,subst_decode,substitutedExponent,totalDegree]
    exact (exponent_body_at _ _ _).eqTrans ((congrMul (word_digit _ _ _ _ h hi)
      (.eqRefl _)).eqTrans (exponent_body_at _ _ _).eqSymm)
  · apply sum_congr_bounded degreeBody degreeBody
    ipra_enter [hi] with [h] using [subst_decode,substitutedExponent,totalDegree,subst_pairT]
    rw [degree_body_at,degree_body_at]
    exact word_digit _ _ _ _ h hi

theorem word_bound (T U e k : PTm n)
    (w : Γ ⊢[PRAAx] word T U e k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] lt e (pw (succ T) U) :=
  lt_congr w.andE₁ (.eqRefl _) (substituted_exponent_bound _ _ _
    (le_congr w.andE₂.eqSymm (.eqRefl _) room))

theorem word_zero (T U : PTm n) : Γ ⊢[PRAAx] word T U zero zero :=
  word_of_counts _ _ _ _ _ (zero_counts_exponent _ _) (zero_counts_total_degree _) (zero_le _)

theorem word_add (T U e f k l : PTm n)
    (he : Γ ⊢[PRAAx] word T U e k)
    (hf : Γ ⊢[PRAAx] word T U f l)
    (room : Γ ⊢[PRAAx] le (k+l) T) :
    Γ ⊢[PRAAx] word T U (e+f) (k+l) :=
  word_of_counts _ _ _ _ _
    ((merge_counts_exponent _ _ _ _).eqTrans (congrAdd he.andE₁ hf.andE₁))
    ((merge_counts_total_degree _ _ _).eqTrans (congrAdd he.andE₂ hf.andE₂)) room

#print axioms decode_at
#print axioms word_digit
#print axioms word_of_counts
#print axioms word_bound
#print axioms word_zero
#print axioms word_add

end LeanProofs.IPRA.Foundations.KroneckerDegrees
