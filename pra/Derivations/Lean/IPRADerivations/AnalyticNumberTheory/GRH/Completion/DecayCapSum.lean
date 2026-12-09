import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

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
  have bS : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift b) := by
    simpa only [Fm.shift, subst_le, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hb.shift
  have BS : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift B) := by
    simpa only [Fm.shift, subst_le, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hB.shift
  have all : Γ ⊢[PRAAx] .all (squareLaw f (Syn.shift N) (Syn.shift y) (Syn.shift X) (Syn.shift b) (Syn.shift B)
      (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_squareLaw]
    · refine .impI ?_
      have h1 : (le zero N :: Γ) ⊢[PRAAx] le one ((b+zero)*B) :=
        Common.one_le_mul _ _ (le_trans hb.wk (le_add_right _ _)) hB.wk
      exact bound_congr (GaussianRationalFiniteSum.sum_zero f y).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded _ _ h1)
    · let N' := Syn.shift N
      let y' := Syn.shift y
      let X' := Syn.shift X
      let b' := Syn.shift b
      let B' := Syn.shift B
      let j : PTm (n+1) := var 0
      let Δ := le (succ j) N' :: squareLaw f N' y' X' b' B' j :: Γ.map Fm.shift
      refine .impI ?_
      have hj : Δ ⊢[PRAAx] le j N' := le_trans (le_succ_self _) Prf.hyp0
      have ih : Δ ⊢[PRAAx] bounded (sum f j y') (two*X'*b'*j) ((b'+j)*B') := Prf.hyp1.impE hj
      have term : Δ ⊢[PRAAx] bounded (inst2 f j y') (X'*(b'*b')) ((b'+j)*(b'+j)*B') :=
        terms.allOpen.wk.wk.impE Prf.hyp0
      have hb' : Δ ⊢[PRAAx] le one b' := bS.wk.wk
      have hB' : Δ ⊢[PRAAx] le one B' := BS.wk.wk
      have hs : Δ ⊢[PRAAx] le one (b'+j) := le_trans hb' (le_add_right _ _)
      have hD1 : Δ ⊢[PRAAx] le one ((b'+j)*B') := Common.one_le_mul _ _ hs hB'
      have hD2 : Δ ⊢[PRAAx] le one ((b'+j)*(b'+j)*B') := Common.one_le_mul _ _ (Common.one_le_mul _ _ hs hs) hB'
      have hD3 : Δ ⊢[PRAAx] le one ((b'+succ j)*B') :=
        Common.one_le_mul _ _ (le_trans hb' (le_add_right _ _)) hB'
      have s := bound_congr (GaussianRationalFiniteSum.sum_succ f j y').eqSymm (.eqRefl _) (.eqRefl _)
        (bounded_sum _ _ _ _ _ _ hD1 hD2 ih term)
      exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hD1 hD2) hD3 s (square_step_arith X' b' B' j hb')
  have final : Γ ⊢[PRAAx] squareLaw f N y X b B N := by
    ipra_simpa_inst [subst_squareLaw] using all.allE N
  have hD : Γ ⊢[PRAAx] le one ((b+N)*B) := Common.one_le_mul _ _ (le_trans hb (le_add_right _ _)) hB
  exact bounded_rescale _ _ _ _ _ hD hB (final.impE (le_refl N)) (square_final_arith X b B N)

/-! ### The dyadic index -/

/-- `a ≤ 2a`. -/
theorem le_double (a : PTm n) : Γ ⊢[PRAAx] le a (two*a) := by
  ipra_le 𝔞 a

/-- `P + 1 ≤ 2P` for `P ≥ 1`. -/
theorem succ_le_double (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] le (succ P) (P*two) := by
  ipra_le sl hP

/-- `2^V ≤ a` gives `V ≤ binaryLength(a)`. -/
theorem binary_length_above (a V : PTm n) (ha : Γ ⊢[PRAAx] le (pw two V) a) :
    Γ ⊢[PRAAx] le V (binaryLength a) := by
  refine .orE (lt_or_le (binaryLength a) V) ?_ Prf.hyp0
  let β := binaryLength a
  let Δ := lt β V :: Γ
  have h1 : Δ ⊢[PRAAx] le a (pw two β) := (binary_length_correct a).andE₁.wk
  have h2 : Δ ⊢[PRAAx] le (pw two (succ β)) (pw two V) := pw_le_pw_exp Common.one_le_two Prf.hyp0
  have h3 : Δ ⊢[PRAAx] lt (pw two β) (pw two (succ β)) :=
    le_congr (.eqRefl _) (pw_succ two β).eqSymm (succ_le_double _ (pw_one_le Common.one_le_two β))
  exact le_lt_absurd _ (le_trans h2 (le_trans ha.wk h1)) h3

/-- `2^(binaryLength a) ≤ 2a` for `a ≥ 1`. -/
theorem binary_length_double (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (pw two (binaryLength a)) (two*a) := by
  let β := binaryLength a
  refine .orE (zero_or_succ β) ?_ ?_
  · let Δ := (β ≐ zero) :: Γ
    have e : Δ ⊢[PRAAx] pw two β ≐ one := (congrAp2 powF Prf.hyp0 (.eqRefl two)).eqTrans (pw_zero two)
    have h : Δ ⊢[PRAAx] le one (two*a) := le_trans ha.wk (le_double a)
    exact le_congr e.eqSymm (.eqRefl _) h
  · let k := pred β
    let Δ := (β ≐ succ k) :: Γ
    have hk : Δ ⊢[PRAAx] lt k β := le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl (succ k))
    have nle := binary_length_minimal a k hk
    have lt' : Δ ⊢[PRAAx] lt (pw two k) a :=
      .orE (lt_or_le (pw two k) a) Prf.hyp0 (.botE _ (nle.wk.impE Prf.hyp0))
    have e : Δ ⊢[PRAAx] pw two β ≐ pw two k*two :=
      (congrAp2 powF Prf.hyp0 (.eqRefl two)).eqTrans (pw_succ two k)
    have h : Δ ⊢[PRAAx] le (pw two k*two) (two*a) := by ipra_le 2*sl lt'+2
    exact le_congr e.eqSymm (.eqRefl _) h

/-- **The dyadic index** of a node `a` above `2^V`. -/
def dyadicIndex (a V : PTm n) : PTm n := monus (binaryLength a) V
ipra_subst dyadicIndex [subst_binaryLength]

/-- `a ≤ 2^L 2^V ≤ 2a` for `L = dyadicIndex a V`, when `2^V ≤ a`. -/
theorem dyadic_index_bounds (a V : PTm n) (ha : Γ ⊢[PRAAx] le (pw two V) a) :
    Γ ⊢[PRAAx] le a (pw two (dyadicIndex a V)*pw two V) ⋏ le (pw two (dyadicIndex a V)*pw two V) (two*a) := by
  let β := binaryLength a
  have hV := binary_length_above a V ha
  have eβ : Γ ⊢[PRAAx] monus β V+V ≐ β := (add_comm _ _).eqTrans (eq_add_of_le hV).eqSymm
  have e : Γ ⊢[PRAAx] pw two (dyadicIndex a V)*pw two V ≐ pw two β :=
    (pw_add two (monus β V) V).eqSymm.eqTrans (congrAp2 powF eβ (.eqRefl two))
  have h1 : Γ ⊢[PRAAx] le one a := le_trans (pw_one_le Common.one_le_two V) ha
  exact .andI (le_congr (.eqRefl _) e.eqSymm (binary_length_correct a).andE₁)
    (le_congr e.eqSymm (.eqRefl _) (binary_length_double a h1))

#print axioms square_sum
#print axioms dyadic_index_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapSum
