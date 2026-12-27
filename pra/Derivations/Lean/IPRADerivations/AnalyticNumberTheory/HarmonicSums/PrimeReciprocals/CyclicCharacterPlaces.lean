import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterTests
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicClassCharacter

/-! # The signed place data supplied by an enlarged class character

Read the character at the canonical split prime itself. The place
values already lie in the fundamental interval, so the graph tests
are automatic for this signed body. Further identities imposed on
the body, such as conjugation, remain separate hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (capacity reader projectorLabel ReductionAt accepted element)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic (representative)
open ModularArithmetic.Jacobi (placeSelector)
open Primes (prime)
open PrimeDigitCharge (traceToOrderProgram traceToOrderProgram_mem_orderData)
open Voronoi (SplitFamily placeData placeReader placeReader_at)

variable {D : PRAModel} {x : D.V} {b : ClassImage} {P : OrderProgram} {err C R l y : PTm 1}
  {f χ : PTm 2} {M p k : PTm 1} {A : TraceOrder 1} {G : RowGenerator 1}

theorem OnClasses.reader_lt (hom : OnClasses D x b l χ R)
    (hE : b.E = P.enlarged.E) (he : b.e = P.enlarged.e)
    (hd : b.d = P.d) (hD : b.D = P.enlarged.D)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (red : ReductionAt D x P.E P.e P.d C err) (a : PTm 1) :
    lt (inst2 χ (inst2 (enlargedPairReader P b C) a (var 0)) (var 0)) R ∈ theory D x := by
  rw [enlargedPairReader_at]
  have up : orderData b.E b.e b.d b.D ∈ theory D x := by
    rw [hE,he,hd,hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  obtain ⟨ix,gc⟩ := red.prepared a
  have ok : good (accepted P.E P.d C a) (norm P.E P.d (element P.E P.e P.d C a))
      ∈ theory D x := ipra_fact [gc] => gc.andE₁
  apply hom.reduced
  refine coprimeNormClass_active up ?_ ?_
  · rw [hd]
    exact (embedEnlarged_spec ord ix).1
  · rw [hE,hd]
    exact ipra_fact [hn := embedEnlarged_norm ord ix,ok] => good_congr_right hn.eqSymm ok

private theorem reads_natural {n : ℕ} {Γ : List (Fm PTm n)} (F : PTm 2) (i v : PTm n)
    {R : PTm n} (small : Γ ⊢[PRAAx] lt (inst2 F i v) R) :
    Γ ⊢[PRAAx] inst2 F i v ≐ rem (representative R ((ZB.ofNat F).val i v)) R := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) small)
  refine (Division.div_mod_of_lt pos small).andE₂.eqSymm.eqTrans (rem_of_eq ?_)
  simp only [ModularArithmetic.representative,ZB.val,ZB.ofNat,LeanProofs.IPRA.SumTactics.inst2_zero]
  exact ((congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _)).eqSymm

theorem reads_place (q h T m E C i : PTm 1)
    (bound : ∀ a : PTm 1, lt (inst2 χ (inst2 f a y) y) R ∈ theory D x) :
    let F := ZB.ofNat (placeReader (projected f χ))
    let v := placeData q h T m E C (pairT y R)
    (inst2 χ (inst2 (placeReader f) i (placeData q h T m E C y)) y ≐
      rem (representative R (F.val i v)) R) ∈ theory D x := by
  intro F v
  have small : lt (inst2 χ (reader f q E m C (placeSelector q h T m i) y) y) R ∈ theory D x := by
    unfold reader projectorLabel
    exact bound _
  ipra_derive [small]
  refine (place_at f χ q h T m E C y R i).eqSymm.eqTrans
    (reads_natural (placeReader (projected f χ)) i v ?_)
  exact lt_congr ((place_at f χ q h T m E C y R i).eqTrans
    (congrInst2 χ (placeReader_at f q h T m E C y i) (.eqRefl y))).eqSymm (.eqRefl R) small

def coefficients (A : TraceOrder 1) (b : ClassImage) (χ : PTm 2) : ZB :=
  ZB.ofNat (placeReader
    (projected (enlargedPairReader (traceToOrderProgram A one) b (capacity A.dim one)) χ))

def parameters (A : TraceOrder 1) (G : RowGenerator 1) (M R : PTm 1) : PTm 1 :=
  placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
    A.E (capacity A.dim one) (pairT (var 0) R)

theorem OnClasses.primeZeros (hom : OnClasses D x b l χ (pw p (succ k))) (c : PTm 1)
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hE : b.E = (traceToOrderProgram A one).enlarged.E)
    (he : b.e = (traceToOrderProgram A one).enlarged.e)
    (hd : b.d = (traceToOrderProgram A one).d)
    (hD : b.D = (traceToOrderProgram A one).enlarged.D)
    (pres : ClassPresentations D x b.E b.e b.d b.D l)
    (cong : b.ProductCongruence D x l) :
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw p (succ k)) c (parameters A G M (pw p (succ k))) ∈ theory D x := by
  have ord := traceToOrderProgram_mem_orderData family.index
  have labels := OrderProgram.enlarged_pairLabels hE he hd hD ord pres cong family.reduction
  have unit := enlargedPairReader_unit hE he hd hD ord family.reduction
  refine primeZeros_of_character family hM (coefficients A b χ) labels hp
    (hom.enlarged hE he hd hD ord pres) unit hom.zeroχ ?_
  intro i _ _
  exact reads_place (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
    A.E (capacity A.dim one) i (hom.reader_lt hE he hd hD ord family.reduction)

#print axioms OnClasses.reader_lt
#print axioms reads_place
#print axioms OnClasses.primeZeros

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
