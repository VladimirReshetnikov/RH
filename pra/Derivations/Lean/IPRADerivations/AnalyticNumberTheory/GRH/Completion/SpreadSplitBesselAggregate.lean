import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstHitWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRank

/-! # The split-prime rank estimate from two single-place projectors

A retains the allowed labels and C retains the allowed primitive labels.
Their rank lower bounds are tested on one copy of the group. Tensor
monotonicity then gives the discarded-rank allowance for all places,
even if some primitive labels were excluded. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open RationalIdempotentBasis renaming rank → matrixRank
open RationalTensorPower (nested aggregate aggregate_labels)
open SpreadSingular (survivors size opposite partition)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits bits_bound primitive_rate)
open Labels.Primitive (rootTest census_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def singleMass (T : PTm 2) (p r k M j : PTm n) :=
  let N := dimension r k
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) (rootData p N)
  Green.total (Green.table T) j (Green.args p N one a)

/-- The always-true marking test retains every allowed single label. -/
def allowedMass (p r k M : PTm n) :=
  singleMass one p r k M (Labels.amount p (two*r+k) M)

theorem single_weight (T : PTm 2) (p r k M j m L : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hs : Γ ⊢[PRAAx] le (two*one) (pred p))
    (size : Γ ⊢[PRAAx] m ≐ survivors p (dimension r k) one)
    (mass : Γ ⊢[PRAAx] le (singleMass T p r k M j) L) :
    let N := dimension r k
    Γ ⊢[PRAAx] le (m*(j*monus p N)) (L*(p*pw p N)) := by
  intro N
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) (rootData p N)
  have cost := Green.contribution (Green.table T) p r k one j (Green.args p N one a) hp hn hs
    (Green.table_bound T p N one a j hp.andE₁ (le_trans Common.one_le_two hn))
  exact le_trans (le_congr (congrMul size.eqSymm (congrMul (.eqRefl _) (pw_one _)))
    (congrMul (.eqRefl _) (pw_one _)) cost) (mul_le_mul_right _ mass)

private theorem aggregate_bound (T : PTm 2) (p x N M s z A C m R K u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] le one M)
    (dims : Γ ⊢[PRAAx] N ≐ succ x) (hn : Γ ⊢[PRAAx] le N p)
    (h : Γ ⊢[PRAAx] nested A C m) :
    let B := pw p N
    let w := monus p N
    let D := p*B
    let j := Labels.goodCount T p x M one z
    (Γ ⊢[PRAAx] le (Totient.phi (monus B one)) (N*size T B z)) →
    (Γ ⊢[PRAAx] le (m*(Labels.amount p x M*w)) (matrixRank A m*D)) →
    (Γ ⊢[PRAAx] le (m*(j*w)) (matrixRank C m*D)) →
    (Γ ⊢[PRAAx] le (R+matrixRank (aggregate A C m s) (pw m s)) (pw m s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (K*K) (pw two u)) →
    (Γ ⊢[PRAAx] le (block p N*u) s) →
    (Γ ⊢[PRAAx] le (K*K*R) (pw m s*two)) := by
  intro B w D j prim all marked total level scale places
  let t := block p N
  let c := size (opposite T) B z
  have n1 := le_congr (.eqRefl _) dims.eqSymm (Common.one_le_succ _)
  have ht : Γ ⊢[PRAAx] le one t := by ipra_pos with [n1] using [t,block]
  have eq := partition (Γ := Γ) T B z
  have gap := primitive_rate p N _ hp.andE₁ n1 prim
  have rare : Γ ⊢[PRAAx] le (t*c+B) (t*B) :=
    le_congr (.eqRefl _) ((mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) eq))
      (add_le_add_left _ gap)
  refine aggregate_labels p N M _ c j s R K t u h (le_trans Common.one_le_two hp.andE₁) hn ht
    ?_ (le_congr (.eqRefl _) eq (le_add_right _ _)) ?_ rare ?_ all marked total level scale places
  · exact le_congr (.eqRefl _) (congrAp2 powF dims.eqSymm (.eqRefl _)) (Labels.count p x M hp hm).andE₁
  · ipra_rw [dims]
    exact Labels.weighted p x M hp hm
  · have cover := Labels.coverage (Γ := Γ) T p x M one z
    ipra_rw [pw_one,pw_one] at cover
    exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (by
      unfold c B
      ipra_rw [dims] using [SpreadSingular.subst_size])) cover

/-- A full ambient projector automatically meets the weighted estimate
for allowed labels, even before their total degree mass is bounded. -/
theorem rank_of_coverage (p r k s A C m R b M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (size : Γ ⊢[PRAAx] m ≐ survivors p (dimension r k) one)
    (h : Γ ⊢[PRAAx] nested A C m)
    (all : (Γ ⊢[PRAAx] le (allowedMass p r k M) (matrixRank A m)) ∨
      (Γ ⊢[PRAAx] matrixRank A m ≐ m))
    (marked : Γ ⊢[PRAAx] le (goodMass p r k one M) (matrixRank C m))
    (total : Γ ⊢[PRAAx] le (R+matrixRank (aggregate A C m s) (pw m s)) (pw m s)) :
    let N := dimension r k
    let K := coefficient b
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] le (two*s) (pred p) ⋏ le (K*K*R) (pw m s*two)) := by
  intro N K level places
  let T := rootTest WordField.evaluation
  let z := rootData p N
  have hk : Γ ⊢[PRAAx] le one K := by ipra_pos with [hb] using [K,coefficient]
  have n1 := le_trans Common.one_le_two hn
  have fit := room_of_level_places p K N M s hk n1 level places
  have hs : Γ ⊢[PRAAx] le one s := le_trans (by ipra_pos with [n1] using [block,bits]) places
  have onePlace := le_trans (mul_le_mul_left two hs) fit.andE₂
  have dims : Γ ⊢[PRAAx] N ≐ succ (two*r+k) := by unfold N dimension; ipra_ring
  refine .andI fit.andE₂ (aggregate_bound T p (two*r+k) N M s z A C m R K _ hp hm dims fit.andE₁ h
    ?_ ?_ ?_ total level (bits_bound _ (Common.one_le_mul _ _ hk hk)) places)
  · exact le_congr (.eqRefl _) (census_at hp n1).andE₁ (le_refl _)
  · rcases all with mass | full
    · exact single_weight one p r k M _ m _ hp hn onePlace size mass
    have count := (Labels.count p (two*r+k) M hp hm).andE₁
    have upper := le_congr (.eqRefl _) (congrAp2 powF dims.eqSymm (.eqRefl p)) count
    refine le_congr (.eqRefl _) (congrMul full.eqSymm (.eqRefl _)) (mul_le_mul_left m ?_)
    exact le_congr (.eqRefl _) (mul_comm _ _)
      (Common.mul_le_mul upper (Common.monus_le_self p N))
  · exact single_weight T p r k M _ m _ hp hn onePlace size marked

theorem rank_of_single (p r k s A C m R b M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (size : Γ ⊢[PRAAx] m ≐ survivors p (dimension r k) one)
    (h : Γ ⊢[PRAAx] nested A C m)
    (all : Γ ⊢[PRAAx] le (allowedMass p r k M) (matrixRank A m))
    (marked : Γ ⊢[PRAAx] le (goodMass p r k one M) (matrixRank C m))
    (total : Γ ⊢[PRAAx] le (R+matrixRank (aggregate A C m s) (pw m s)) (pw m s)) :
    let N := dimension r k
    let K := coefficient b
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] le (two*s) (pred p) ⋏ le (K*K*R) (pw m s*two)) := by
  exact rank_of_coverage p r k s A C m R b M hp hb hm hn size h (.inl all) marked total

#print axioms single_weight
#print axioms rank_of_coverage
#print axioms rank_of_single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
