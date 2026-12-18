import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerSearch

/-! # A split spanning list supplies full coordinates on the intertwiner space -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k w z T B V y : PTm n}
variable {U S R : PTm 2}

def inLowerSpan (U S : PTm 2) (p d t k w z V : PTm n) :=
  Fm.ex (lt (var 0) (size (Syn.shift p) (Syn.shift d) (Syn.shift k)) ⋏
    lower U S (Syn.shift p) zero (Syn.shift d) (Syn.shift t) (Syn.shift k)
      (var 0) (Syn.shift w) (Syn.shift z) ≐ Syn.shift V)

def spansIntertwiners (U S : PTm 2) (p d t k T B w z : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift t) (Syn.shift d)) ⟶
    (mul (Syn.shift p) (Syn.shift t) (Syn.shift t) (Syn.shift d) (Syn.shift T) (var 0) ≐
      mul (Syn.shift p) (Syn.shift t) (Syn.shift d) (Syn.shift d) (var 0) (Syn.shift B)) ⟶
    inLowerSpan U S (Syn.shift p) (Syn.shift d) (Syn.shift t) (Syn.shift k)
      (Syn.shift w) (Syn.shift z) (var 0))

def splitBasis (U S R : PTm 2) (p d t k T B w z y : PTm n) :=
  homGenerators U p d t k T B w ⋏ splitMaps U R p d t k w y ⋏ spansIntertwiners U S p d t k T B w z

ipra_subst inLowerSpan [Syn.shift_subst,Syn.subst_shift,subst_size,subst_lower]
ipra_subst spansIntertwiners [Syn.shift_subst,Syn.subst_shift,subst_size,subst_mul,subst_inLowerSpan]
ipra_subst splitBasis [subst_homGenerators,subst_splitMaps,subst_spansIntertwiners]

theorem spansIntertwiners_at (h : Γ ⊢[PRAAx] spansIntertwiners U S p d t k T B w z)
    (hv : Γ ⊢[PRAAx] lt V (size p t d)) (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] inLowerSpan U S p d t k w z V := by
  unfold spansIntertwiners at h
  ipra_elim h at V with [hv,e] using [subst_size,subst_mul,subst_inLowerSpan]

theorem lower_decoder (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y) (hv : Γ ⊢[PRAAx] inLowerSpan U S p d t k w z V) :
    let a := inst2 (decoder U S) V (decoderData p d t k w z)
    Γ ⊢[PRAAx] lt a (size p d k) ⋏ lower U S p zero d t k a w z ≐ V := by
  dsimp only
  unfold inLowerSpan at hv
  ipra_rcases hv as ⟨a⟩ with [hp,hc,h] using
    [subst_rowChart,subst_splitMaps,subst_decoderData,subst_size,subst_lower,subst_inst2]
  have e := (congrInst2 _ a.andE₂.eqSymm (.eqRefl _)).eqTrans (decoder_lower hp hc h a.andE₁)
  ipra_rw [e] using [subst_lower]
  exact a

theorem coordinates_of_splitBasis (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitBasis U S R p d t k T B w z y) :
    Γ ⊢[PRAAx] homCoordinates U S (decoder U S) p d t k T B w z (decoderData p d t k w z) := by
  refine .andI (parametrizes_of_split hp hc h.andE₂.andE₁ h.andE₁) ?_
  unfold spansHom
  ipra_enter [hv,e] with [hp,hc,h] using [subst_size,subst_lower,subst_mul,subst_inst2,
    subst_rowChart,subst_splitBasis,subst_decoderData]
  exact lower_decoder hp hc h.andE₂.andE₁ (spansIntertwiners_at h.andE₂.andE₂ hv e)

#print axioms coordinates_of_splitBasis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
