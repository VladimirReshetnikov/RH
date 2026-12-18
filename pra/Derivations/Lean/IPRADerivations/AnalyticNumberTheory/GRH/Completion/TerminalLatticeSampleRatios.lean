import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAuxiliary
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotient
import IPRADerivations.Foundations.SequenceSegments

/-! # Compute the two correction factors in the quotient field

Append the two ratios before the support addresses. Any subsequent
extension of the list, including the selected basis, preserves their
values. The denominators need no supplied inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length stores
  stores_append stores_right stored_lt stored_at entry_congr subst_stores)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open RationalMonicQuotient (quotient equation zero_numerator)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalIndexSplit (paired subst_paired)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalQuotientDomain (domain)
open TerminalQuotientKernel (zeroAt subst_zeroAt)
open TerminalTraceGram (Data)

section
variable {n : ℕ} {Γ : List (Fm PTm n)}

def liveRatio (A B m : PTm n) :=
  rowShape A m zero ⋏ rowShape B m zero ⋏ neg (zeroAt A m) ⋏ neg (zeroAt B m)

ipra_subst liveRatio [subst_rowShape,subst_zeroAt,neg]

theorem live_of_pair (F A B C m : PTm n) (eq : Γ ⊢[PRAAx] paired F A B C m)
    (ha : Γ ⊢[PRAAx] neg (zeroAt A m)) : Γ ⊢[PRAAx] neg (zeroAt C m) :=
  .impI (ha.wk.impE (zero_numerator F A B C m eq.wk Prf.hyp0))

theorem ratio_equation (F A B m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m) (live : Γ ⊢[PRAAx] liveRatio A B m) :
    let R := rows (quotient F A B m) m
    Γ ⊢[PRAAx] paired F A B R m ⋏ neg (zeroAt R m) := by
  unfold liveRatio at live
  ipra_rcases live as ⟨sa,sb,ha,hb⟩
  have reg := TerminalQuotientDomain.full F B m hm len hf sb field hb
  have eq : Γ ⊢[PRAAx] paired F A B (rows (quotient F A B m) m) m :=
    equation F A B m hm len hf sa sb reg
  exact .andI eq (live_of_pair F A B (rows (quotient F A B m) m) m eq ha)

theorem stored_polynomial {Q L i : PTm n} (store : Γ ⊢[PRAAx] stores L i (singleton Q)) :
    Γ ⊢[PRAAx] polynomial L i ≐ Q := by
  have hi : Γ ⊢[PRAAx] lt zero (length (singleton Q)) :=
    le_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one)
  exact (for_index L i (lt_congr (add_zero i) (.eqRefl _) (stored_lt store hi))).eqTrans
    ((entry_congr (.eqRefl _) (add_zero i).eqSymm).eqTrans
      ((stored_at store hi).eqTrans (singleton_lookup Q)))

private theorem stored_pair (L G Z tail : PTm n) :
    let T := append (append (append L (singleton G)) (singleton Z)) tail
    Γ ⊢[PRAAx] stores T (length L) (singleton G) ⋏ stores T (succ (length L)) (singleton Z) := by
  intro T
  refine .andI (stores_append tail (stores_append (singleton Z) (stores_right L (singleton G)))) ?_
  have e : Γ ⊢[PRAAx] length (append L (singleton G)) ≐ succ (length L) :=
    (append_length _ _).eqTrans ((congrAdd (.eqRefl _) (singleton_length _)).eqTrans
      (succ_eq_add_one _).eqSymm)
  ipra_rw [← e] using [subst_stores]
  exact stores_append tail (stores_right (append L (singleton G)) (singleton Z))

theorem ratio_addresses (L G Z tail : PTm n) :
    let T := append (append (append L (singleton G)) (singleton Z)) tail
    Γ ⊢[PRAAx] polynomial T (length L) ≐ G ⋏ polynomial T (succ (length L)) ≐ Z := by
  have s := stored_pair (Γ := Γ) L G Z tail
  exact .andI (stored_polynomial s.andE₁) (stored_polynomial s.andE₂)

theorem stored_ratio (F A B m L i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m) (live : Γ ⊢[PRAAx] liveRatio A B m)
    (store : Γ ⊢[PRAAx] stores L i (singleton (quotient F A B m))) :
    let R := rows (normalized (polynomial L i) m) m
    Γ ⊢[PRAAx] paired F A B R m ⋏ neg (zeroAt R m) := by
  dsimp only
  ipra_rw [stored_polynomial store,RationalMonicQuotient.fixed F A B m] using
    [subst_paired,subst_rows,subst_normalized,subst_zeroAt,neg]
  exact ratio_equation F A B m hm len hf field live

def ratioData (a : Data n) (L : PTm n) : Data n :=
  { a with gamma := length L, volume := succ (length L) }

def ratioList (a : Data n) (L A B X Y : PTm n) :=
  let F := rows (normalized a.generator a.degree) a.degree
  append (append L (singleton (quotient F A B a.degree))) (singleton (quotient F X Y a.degree))

end

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L A B X Y tail r : PTm 1)

theorem ratio_factors (h : Γ ⊢[PRAAx] fieldInput a L r)
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎ liveRatio A B a.degree)
    (z : Γ ⊢[PRAAx] liveRatio X Y a.degree) :
    let f := fixed (ratioData a L) (append (ratioList a L A B X Y) tail) r
    Γ ⊢[PRAAx] (monus a.columns r ≐ zero ⋎
      paired f.F A B f.G a.degree ⋏ neg (zeroAt f.G a.degree)) ⋏
      paired f.F X Y f.Z a.degree ⋏ neg (zeroAt f.Z a.degree) := by
  intro f
  let P := normalized a.generator a.degree
  let F := rows P a.degree
  let T := append (ratioList a L A B X Y) tail
  have stored := stored_pair (Γ := Γ) L (quotient F A B a.degree) (quotient F X Y a.degree) tail
  have hm : Γ ⊢[PRAAx] le one a.degree := h.andE₁
  have field : Γ ⊢[PRAAx] domain F a.degree := h.andE₂.andE₂.andE₁
  have len : Γ ⊢[PRAAx] length F ≐ a.degree := sequence_length TerminalCrossScalar.body a.degree P
  have shape := shaped (Γ := Γ) P a.degree
  have vz := stored_ratio F X Y a.degree T (succ (length L)) hm len shape field z stored.andE₂
  refine .andI ?_ vz
  ipra_cases g as [empty,active] with [hm,field,len,shape,stored]
  · exact .orI₁ empty
  · have vg := stored_ratio F A B a.degree T (length L) hm len shape field active stored.andE₁
    exact .orI₂ vg

#print axioms live_of_pair
#print axioms ratio_equation
#print axioms ratio_addresses
#print axioms stored_ratio
#print axioms ratio_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
