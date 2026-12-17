import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenCriterion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCensus

/-! Price the regular representation before the source
matrices are chosen. The closed field census supplies the
primitive count in the rank estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits bits_bound)
open Labels.Primitive (rootTest census_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open private room from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelLevel

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootData (p N : PTm n) :=
  let H := firstMonicIrreducibleWord p N
  pairT (WordField.size p N) (WordField.args p N H (WordField.maximal p N H))

def complement (p r k s A m M : PTm n) :=
  let N := dimension r k
  let J := rootTest WordField.evaluation
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) (rootData p N)
  let j := Labels.Tuples.good Labels.accept J s a
  Green.complement (Green.table J) j (Green.args p N s a) (survivors p N s)
    (RegularFrame.ideal p N s A m)

/-- Sum of the squares of the degrees for the good tuples at one level. -/
def goodMass (p r k s M : PTm n) :=
  let N := dimension r k
  let J := rootTest WordField.evaluation
  let z := rootData p N
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) z
  let j := Labels.goodCount J p (two*r+k) M s z
  Green.total (Green.table J) j (Green.args p N s a)

/-- Counting only needs disjointness of the discarded space and the good
constituents. They need not exhaust the regular representation. -/
theorem rank_of_disjoint (p r k s R b M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (split : Γ ⊢[PRAAx] le (R + goodMass p r k s M) (survivors p (dimension r k) s)) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] le (two*s) (pred p) ⋏ le (K*K*R) (G*two)) := by
  intro N G K level places
  let B := pw p N
  let J := rootTest WordField.evaluation
  let z := rootData p N
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) z
  let j := Labels.goodCount J p (two*r+k) M s z
  have hk : Γ ⊢[PRAAx] le one K := by ipra_pos with [hb] using [K,coefficient]
  have n1 := le_trans Common.one_le_two hn
  have fit := room p K N M s hp.andE₁ hk n1 hm level places
  have prim : Γ ⊢[PRAAx] le (Totient.phi (monus B one)) (N*SpreadSingular.size J B z) :=
    le_congr (.eqRefl _) (census_at hp n1).andE₁ (le_refl _)
  have cost := Green.contribution (Green.table J) p r k s j (Green.args p N s a) hp hn fit.andE₂
    (Green.table_bound J p N s a j hp.andE₁ n1)
  change Γ ⊢[PRAAx] le (R + Green.total (Green.table J) j (Green.args p N s a)) G at split
  have mass : Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s) := by
    ipra_le sl cost + 𝔞 (pw (p*B) s)*sl split
  have dims : Γ ⊢[PRAAx] N ≐ succ (two*r+k) := by unfold N dimension; ipra_ring
  have width := fit.andE₁
  unfold B at prim mass
  ipra_rw [dims] at width
  ipra_rw [dims] at prim using [Totient.phi,subst_ap1,SpreadSingular.subst_size]
  ipra_rw [dims] at mass
  ipra_rw [dims] at level
  ipra_rw [dims] at places using [Labels.PrimeFactors.subst_block]
  exact .andI fit.andE₂ (Labels.rank_bound J p (two*r+k) M s z G R K _ hp width hm prim mass level
    (bits_bound _ (Common.one_le_mul _ _ hk hk)) places)

theorem rank (p r k s A m b M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (coeff : Γ ⊢[PRAAx] complement p r k s A m M) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    let R := RegularFrame.size p N s A m
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] le (two*s) (pred p) ⋏ le (K*K*R) (G*two)) := by
  let N := dimension r k
  let J := rootTest WordField.evaluation
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) (rootData p N)
  let j := Labels.Tuples.good Labels.accept J s a
  have f : Γ ⊢[PRAAx] SpreadSingular.field p N :=
    .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have split := Green.dimension_sum (Green.table J) p N s A m j (Green.args p N s a) f coeff
  exact rank_of_disjoint p r k s _ b M hp hb hm hn (le_congr (.eqRefl _) split (le_refl _))

#print axioms rank_of_disjoint
#print axioms rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
