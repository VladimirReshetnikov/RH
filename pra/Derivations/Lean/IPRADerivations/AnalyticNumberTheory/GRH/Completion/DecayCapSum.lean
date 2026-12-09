import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Summing an inverse-square envelope, and the dyadic index of a node

Two tools for the dyadic summation of the decaying stage-zero quadrature.

## The inverse-square sum

For a Gaussian rational body `f` with `|f_i| ≤ X b²/((b + i)² B)` for every `i < N` (`b, B ≥ 1`),

  `|∑_(i<N) f_i| ≤ 2 X b N/((b + N) B) ≤ 2 X b/B`.

The invariant is proved by quantifier-free induction on the number of terms: the triangle inequality
adds `X b²/((b+j)² B)` to `2 X b j/((b+j) B)`, and

  `2 j/(s) + b/s² ≤ 2 (j+1)/(s+1)`  (`s = b + j`),  i.e.  `(2 j s + b)(s + 1) + b (s - 1) = 2 (j+1) s²`.

So the sum over a window of ANY length is bounded by `2 X b/B`: the window enters only through the
per-term bound.

## The dyadic index

For a node `a ≥ 2^V` the index `L = binaryLength(a) ∸ V` (`dyadicIndex`) places `a` in its dyadic
block above `2^V`: `a ≤ 2^L 2^V ≤ 2a`.

Proved here, as object derivations for free terms:

* `square_step_arith`, `square_final_arith`: the arithmetic of the induction;
* `square_sum`: **the inverse-square sum** `|∑_(i<N) f_i| ≤ 2 X b/B`;
* `binary_length_above`, `binary_length_double`: `2^V ≤ a` gives `V ≤ binaryLength(a)`; `a ≥ 1`
  gives `2^(binaryLength a) ≤ 2a`;
* `dyadic_index_bounds`: `a ≤ 2^L 2^V ≤ 2a` for `L = dyadicIndex a V`, when `2^V ≤ a`.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal subst_binaryLength)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open DensityUpperCap (bounded_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The inverse-square sum -/

/-- The arithmetic of one step of the induction. -/
theorem square_step_arith (X b B j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (((two*X*b*j)*((b+j)*(b+j)*B)+(X*(b*b))*((b+j)*B))*((b+succ j)*B))
      ((two*X*b*succ j)*(((b+j)*B)*((b+j)*(b+j)*B))) := by
  ipra_le 𝔞 X*𝔞 b*𝔞 b*(𝔞 b+𝔞 j)*𝔞 B*𝔞 B*sl hb+𝔞 X*𝔞 b*𝔞 b*(𝔞 b+𝔞 j)*𝔞 B*𝔞 B*𝔞 j

/-- The arithmetic of the conclusion: `2 X b N/((b+N) B) ≤ 2 X b/B`. -/
theorem square_final_arith (X b B N : PTm n) :
    Γ ⊢[PRAAx] le ((two*X*b*N)*B) ((two*X*b)*((b+N)*B)) := by
  ipra_le 2*𝔞 X*𝔞 b*𝔞 b*𝔞 B

/-- The invariant of the inverse-square sum. -/
def squareLaw (f : PTm 2) (N y X b B j : PTm n) : Fm PTm n :=
  le j N ⟶ bounded (sum f j y) (two*X*b*j) ((b+j)*B)
ipra_subst squareLaw [GaussianRationalMetric.subst_bounded, subst_sum]

/-- The term hypothesis of the inverse-square sum: `|f_i| ≤ X b²/((b+i)² B)` for every `i < N`. -/
def squareTerms (f : PTm 2) (N y X b B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 f (var 0) (Syn.shift y)) (Syn.shift X*(Syn.shift b*Syn.shift b))
      ((Syn.shift b+var 0)*(Syn.shift b+var 0)*Syn.shift B))

/-- **The inverse-square sum**: `|∑_(i<N) f_i| ≤ 2 X b/B`. -/
theorem square_sum (f : PTm 2) (N y X b B : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B)
    (terms : Γ ⊢[PRAAx] squareTerms f N y X b B) :
    Γ ⊢[PRAAx] bounded (sum f N y) (two*X*b) B := by
  refine bounded_rescale _ _ _ _ _ (by ipra_pos [hb, hB]) hB ?_ (square_final_arith X b B N)
  ipra_induct_upto N (by simp [bounded, RationalArgmin.rationalLE, le_QF])
    using [GaussianRationalMetric.subst_bounded, subst_sum]
  · exact bound_congr (GaussianRationalFiniteSum.sum_zero f y).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded _ _ (by ipra_pos [hb, hB]))
  · ipra_step [ih, hlt] with [hb, hB]
    exact bounded_rescale _ _ _ _ _ (by ipra_pos [hb, hB] using [Syn.shift]) (by ipra_pos [hb, hB] using [Syn.shift])
      (bound_congr (GaussianRationalFiniteSum.sum_succ f (var 0) (Syn.shift y)).eqSymm (.eqRefl _) (.eqRefl _)
        (bounded_sum _ _ _ _ _ _ (by ipra_pos [hb, hB] using [Syn.shift]) (by ipra_pos [hb, hB] using [Syn.shift]) ih (terms.allOpen.wk.wk.impE hlt)))
      (square_step_arith (Syn.shift X) (Syn.shift b) (Syn.shift B) (var 0) hb)

/-! ### The dyadic index -/

/-- `a ≤ 2a`. -/
theorem le_double (a : PTm n) : Γ ⊢[PRAAx] le a (two*a) := by ipra_le 𝔞 a

/-- `P + 1 ≤ 2P` for `P ≥ 1`. -/
theorem succ_le_double (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] le (succ P) (P*two) := by ipra_le sl hP

/-- `2^V ≤ a` gives `V ≤ binaryLength(a)`. -/
theorem binary_length_above (a V : PTm n) (ha : Γ ⊢[PRAAx] le (pw two V) a) :
    Γ ⊢[PRAAx] le V (binaryLength a) := by
  ipra_cases (lt_or_le (binaryLength a) V) as [hlt, hle] with [ha]
  · exact le_lt_absurd _
      (le_trans (pw_le_pw_exp Common.one_le_two hlt) (le_trans ha (binary_length_correct a).andE₁))
      (le_congr (.eqRefl _) (pw_succ two _).eqSymm (succ_le_double _ (pw_one_le Common.one_le_two _)))
  · exact hle

/-- `2^(binaryLength a) ≤ 2a` for `a ≥ 1`. -/
theorem binary_length_double (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (pw two (binaryLength a)) (two*a) := by
  ipra_cases (zero_or_succ (binaryLength a)) as [h0, hs] with [ha]
  · ipra_rw [h0, pw_zero two]; exact le_trans ha (le_double a)
  · let k := pred (binaryLength a)
    ipra_cases (lt_or_le (pw two k) a) as [hlt, hle] with [hs]
    · ipra_rw [hs, pw_succ two k]; ipra_le 2*sl hlt+2
    · exact .botE _ ((binary_length_minimal a k (le_congr (.eqRefl _) hs.eqSymm (le_refl (succ k)))).impE hle)

/-- **The dyadic index** of a node `a` above `2^V`. -/
def dyadicIndex (a V : PTm n) : PTm n := monus (binaryLength a) V
ipra_subst dyadicIndex [subst_binaryLength]

/-- `a ≤ 2^L 2^V ≤ 2a` for `L = dyadicIndex a V`, when `2^V ≤ a`. -/
theorem dyadic_index_bounds (a V : PTm n) (ha : Γ ⊢[PRAAx] le (pw two V) a) :
    Γ ⊢[PRAAx] le a (pw two (dyadicIndex a V)*pw two V) ⋏ le (pw two (dyadicIndex a V)*pw two V) (two*a) :=
  let β := binaryLength a
  have e : Γ ⊢[PRAAx] pw two (dyadicIndex a V)*pw two V ≐ pw two β :=
    (pw_add two (monus β V) V).eqSymm.eqTrans
      (congrAp2 powF ((add_comm _ _).eqTrans (eq_add_of_le (binary_length_above a V ha)).eqSymm) (.eqRefl two))
  .andI (le_congr (.eqRefl _) e.eqSymm (binary_length_correct a).andE₁)
    (le_congr e.eqSymm (.eqRefl _) (binary_length_double a (le_trans (pw_one_le Common.one_le_two V) ha)))

#print axioms square_sum
#print axioms dyadic_index_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapSum
