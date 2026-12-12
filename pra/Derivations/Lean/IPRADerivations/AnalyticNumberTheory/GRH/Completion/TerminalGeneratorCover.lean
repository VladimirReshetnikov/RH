import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

/-! Turn the forward choice of nearby samples into coverage in
the direction used by the Gram tests. Two generator images cannot
choose the same index when 2Q < R. The finite inverse then supplies
a generator label for each sample, including repeated sample slots. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCover

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open FiniteInjectionInverse (injective preimage preimage_spec)
open GaussianRationalPermutationSum (boundedRange)
open GaussianRationalSeparatedDeflation (separation separated_at)
open GaussianRationalDistanceOrder (distance_triangle_same distance_symmetric distance_congr)
open TerminalGeneratorProduct (pick paired roots demand all_paired)
open TerminalGeneratorSide (generator cover hit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (A Z m R : PTm n) := pairT (pairT A Z) (pairT m R)
def body : PTm 2 := pick (fstT (fstT (var 1))) (sndT (fstT (var 1)))
  (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst data

theorem body_at (A Z m R i : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (data A Z m R) ≐ pick A Z m R i := by
  ipra_eval [body,data]

theorem reverse (A Z m Q R i j : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hQ : Γ ⊢[PRAAx] le one Q)
    (hR : Γ ⊢[PRAAx] le one R) (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R) (b : Γ ⊢[PRAAx] paired A Z m R)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (eq : Γ ⊢[PRAAx] pick A Z m R i ≐ pick A Z m R j) : Γ ⊢[PRAAx] le j i := by
  ipra_specialize b at i as bi with [hi] using [paired]
  ipra_specialize b at j as bj with [hj] using [paired]
  have t := distance_congr (.eqRefl _) (entry_congr (.eqRefl Z) eq) (.eqRefl _) (.eqRefl _) bi.andE₂
  have u := distance_triangle_same _ _ _ _ _ _ hR bj.andE₂ (distance_symmetric _ _ _ _ hR t)
  ipra_cases (lt_or_le i j) as [l,r] with [ha,hj,sep,hQ,hR,u,late]
  · have low := separated_at A Q i j sep (lt_congr (.eqRefl _) ha.eqSymm hj) l
    have bad := GaussianRationalLowerOrder.lower_upper_order _ one Q _ R hQ hR low u
    exact le_lt_absurd _ (le_congr (one_mul _) (by ipra_ring) bad) late
  · exact r

theorem permutation (A Z m Q R : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hQ : Γ ⊢[PRAAx] le one Q)
    (hR : Γ ⊢[PRAAx] le one R) (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R) (b : Γ ⊢[PRAAx] paired A Z m R) :
    Γ ⊢[PRAAx] boundedRange body m (data A Z m R) ⋏ injective body m (data A Z m R) := by
  refine .andI ?_ ?_
  · unfold boundedRange
    ipra_enter [hi]
    exact lt_congr (body_at _ _ _ _ _).eqSymm (.eqRefl _) (b.allOpen.wk.impE hi).andE₁
  · unfold injective
    ipra_enter [hi,hj,eq] with [ha,hQ,hR,sep,late,b]
    ipra_scope [i,j] sh Δ shifting [A,Z,m,R]
    have same := (body_at (Γ := Δ) A' Z' m' R' i).eqSymm.eqTrans
      (eq.eqTrans (body_at A' Z' m' R' j))
    exact le_antisymm (reverse _ _ _ _ _ _ _ ha hQ hR sep late b hj hi same.eqSymm)
      (reverse _ _ _ _ _ _ _ ha hQ hR sep late b hi hj same)

theorem hit_of_near (A m z R i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (d : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded z (entry A i) one R) :
    Γ ⊢[PRAAx] hit A m z R := by
  refine .exI i ?_
  simpa [hit,one] using Prf.andI hi d

theorem invert (A Z m R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (b : Γ ⊢[PRAAx] paired A Z m R)
    (p : Γ ⊢[PRAAx] boundedRange body m (data A Z m R) ⋏ injective body m (data A Z m R)) :
    Γ ⊢[PRAAx] cover A m Z R := by
  unfold cover
  ipra_enter [hs] with [hR,b,p]
  ipra_scope s sh Δ shifting [A,Z,m,R]
  let i := preimage body m' (data A' Z' m' R') s
  have w := preimage_spec body _ _ _ p.andE₁ p.andE₂ hs
  have hi : Δ ⊢[PRAAx] lt i m' := w.andE₁
  ipra_specialize b at i as ok with [hi] using [paired]
  have e := (body_at (Γ := Δ) A' Z' m' R' i).eqSymm.eqTrans w.andE₂
  have d := distance_congr (.eqRefl _) (entry_congr (.eqRefl Z') e) (.eqRefl _) (.eqRefl _) ok.andE₂
  exact hit_of_near _ _ _ _ _ hi (distance_symmetric _ _ _ _ hR d)

theorem coverage (A m H Q D R S : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hm : Γ ⊢[PRAAx] le one m) (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (pay : Γ ⊢[PRAAx] le (demand m H Q R) D) (mesh : Γ ⊢[PRAAx] le (demand m H Q R) S) :
    Γ ⊢[PRAAx] cover A m (roots A m S) R := by
  have hR := le_trans (Common.one_le_succ _) late
  have b := all_paired _ _ _ _ _ _ _ h hm hR pay mesh
  unfold generator at h
  ipra_rcases h as ⟨ha,hH,hQ,a,sep,p,ok,hD⟩
  exact invert _ _ _ _ hR b (permutation _ _ _ _ _ ha hQ hR sep late b)

#print axioms permutation
#print axioms coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCover
