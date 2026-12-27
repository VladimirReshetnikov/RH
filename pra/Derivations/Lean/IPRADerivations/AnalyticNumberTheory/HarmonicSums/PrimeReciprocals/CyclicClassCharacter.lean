import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterReader
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedOrderPullbackAndRepresentedQuotients

/-! # Additive characters of the enlarged class image

Only active classes have to satisfy the character law. For a pair of
realized labels, decode their representatives and apply additivity to
their product and its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

theorem completion_of_sum {n : ℕ} {Γ : List (Fm PTm n)} {i j z R : PTm n}
    (hr : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R)
    (hz : Γ ⊢[PRAAx] lt z R) (hs : Γ ⊢[PRAAx] rem (rem (i+j) R + z) R ≐ zero) :
    Γ ⊢[PRAAx] z ≐ inst3 cyclicCompletionOp i j R := by
  have pos := Common.pos_of_one_le hr
  have ri := (Division.div_mod_of_lt pos hi).andE₂
  have rj := (Division.div_mod_of_lt pos hj).andE₂
  have rt := (Division.div_mod_of_lt pos (cyclicCompletionOp_lt (a := i) (b := j) hr)).andE₂
  refine (Division.div_mod_of_lt pos hz).andE₂.eqSymm.eqTrans (Prf.eqTrans ?_ rt)
  let v := quo (monus (R+R) (rem i R + rem j R)) R
  refine Division.rem_eq_of_add_mul_eq (i := one+one)
    (j := v + quo (i+j) R + quo (rem (i+j) R + z) R) ?_
  have d : Γ ⊢[PRAAx] dvd R (rem (i+j) R + z) := hs
  ipra_lc [v] natEq (factor_of_dvd d) + natEq (div_mod_eq (i+j) R)
    - natEq (cyclicCompletionOp_balance hr i j) + natEq ri + natEq rj

structure OnClasses (D : PRAModel) (x : D.V) (b : ClassImage) (k : PTm 1)
    (χ : PTm 2) (R : PTm 1) : Prop where
  zeroχ : (inst2 χ zero (var 0) ≐ zero) ∈ theory D x
  reduced : ∀ {a}, b.Live D x a → lt (inst2 χ (b.label a) (var 0)) R ∈ theory D x
  product : ∀ {a u}, b.Live D x a → b.Live D x u →
    (inst2 χ (b.label (b.times k a u)) (var 0) ≐
      rem (inst2 χ (b.label a) (var 0) + inst2 χ (b.label u) (var 0)) R) ∈ theory D x

variable {D : PRAModel} {x : D.V} {p : OrderProgram} {b : ClassImage} {k R : PTm 1}
  {χ : PTm 2} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem OnClasses.triple {a u w : PTm 1} (hom : OnClasses D x b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D x)
    (pres : ClassPresentations D x b.E b.e b.d b.D k)
    (ha : b.Live D x a) (hu : b.Live D x u) (hw : b.Live D x w)
    (hit : (b.times k (b.times k a u) w ≐ b.principal) ∈ theory D x) :
    (inst2 χ (b.label w) (var 0) ≐ inst3 cyclicCompletionOp
      (inst2 χ (b.label a) (var 0)) (inst2 χ (b.label u) (var 0)) R) ∈ theory D x := by
  have pr : (b.label b.principal ≐ zero) ∈ theory D x := ipra_fact [ord] =>
    ClassImage.label_principal ord
  ipra_derive [hi := hom.reduced ha,hj := hom.reduced hu,hz := hom.reduced hw,
    mul := hom.product ha hu,inv := hom.product (pres.active ord ha hu) hw,
    eq := b.label_congr hit,pr,origin := hom.zeroχ]
  refine completion_of_sum (le_trans (Common.one_le_succ _) hi) hi hj hz ?_
  exact ipra_chain [← rem_of_eq (congrAdd mul (.eqRefl _)),← inv,
    congrInst2 χ (eq.eqTrans pr) (.eqRefl _),origin]

theorem OnClasses.compatible_of_bound (hom : OnClasses D x b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D x)
    (pres : ClassPresentations D x b.E b.e b.d b.D k)
    (bound : ∀ {r X i}, L r X i → lt i b.card ∈ theory D x) :
    compatible D x L (b.completionOp k) χ (var 0) R := by
  intro r s X Y i j li lj
  have a := ipra_fact [ord,hi := bound li] => ClassImage.decode_spec ord hi
  have u := ipra_fact [ord,hj := bound lj] => ClassImage.decode_spec ord hj
  have ha : b.Live D x (b.decode i) := ipra_fact [a] => a.andE₁
  have hu : b.Live D x (b.decode j) := ipra_fact [u] => u.andE₁
  have prod := pres.active ord ha hu
  have rel := hom.triple ord pres ha hu (pres.classInverse_active ord prod)
    (pres.times_classInverse_right ord prod)
  rw [b.completionOp_at]
  ipra_derive [a,u,rel]
  exact rel.eqTrans (congrInst3 cyclicCompletionOp
    (congrInst2 χ a.andE₂ (.eqRefl _)) (congrInst2 χ u.andE₂ (.eqRefl _)) (.eqRefl R))

theorem OnClasses.enlarged (hom : OnClasses D x b k χ R)
    (hE : b.E = p.enlarged.E) (he : b.e = p.enlarged.e)
    (hd : b.d = p.d) (hD : b.D = p.enlarged.D)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (pres : ClassPresentations D x b.E b.e b.d b.D k) :
    compatible D x (enlargedPairRelation p b D x) (b.completionOp k) χ (var 0) R := by
  have up : orderData b.E b.e b.d b.D ∈ theory D x := by
    rw [hE,he,hd,hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  apply hom.compatible_of_bound up pres
  rintro r X i ⟨ix,ok,eq⟩
  have it : integerRect (embedEnlarged p.basis p.d p.denom X) b.d one ∈ theory D x := by
    rw [hd]
    exact (embedEnlarged_spec ord ix).1
  have hn : (norm b.E b.d (embedEnlarged p.basis p.d p.denom X) ≐ norm p.E p.d X)
      ∈ theory D x := by
    rw [hE,hd]
    exact embedEnlarged_norm ord ix
  have live := coprimeNormClass_active up it (ipra_fact [hn,ok] => good_congr_right hn.eqSymm ok)
  ipra_derive [up,live,eq]
  exact lt_congr eq (.eqRefl _) (ClassImage.label_lt up live)

#print axioms completion_of_sum
#print axioms OnClasses.triple
#print axioms OnClasses.compatible_of_bound
#print axioms OnClasses.enlarged

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
