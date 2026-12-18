import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarEstimates

/-! # Exact intermediate radii for a constant pair

The two strict inequalities are necessary at any intermediate radii.
If they hold, taking the absolute values of the constants as radii
suffices at any mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGramProducer (Rates)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (u g v D : PTm 1)

def ratesFit :=
  lt (zabs (numeratorOf g)*z.gammaDen) (z.gammaNum*denominatorOf g) ⋏
    lt z.volumeDen (z.volumeNum*D)

def exactRadii :=
  { b with gammaNum := zabs (numeratorOf g), gammaDen := denominatorOf g
           volumeNum := zabs (ZT.ofNat one), volumeDen := D }

variable (hm : Γ ⊢[PRAAx] le one a.degree)
variable (labels : Γ ⊢[PRAAx] constantLabels (compile a L r u).gamma a.degree g ⋏
  constantLabels (compile a L r u).volume a.degree v)
variable (hd : Γ ⊢[PRAAx] le one D)
variable (rep : Γ ⊢[PRAAx] RationalArithmetic.represents v (ZT.ofNat one) D)

include hm labels hd rep

theorem rates_necessary (src : Γ ⊢[PRAAx] estimates a L r z b u) :
    Γ ⊢[PRAAx] ratesFit z g D := by
  have both := src.andE₂.andE₂.andE₂.andE₂.andE₂
  have γ := necessary_rate hm labels.andE₁ (RationalArgmin.denominator_positive g)
    (RationalRepresentations.represents_self g) both.andE₁
  have price := necessary_rate hm labels.andE₂ hd rep both.andE₂
  exact .andI γ (lt_congr ((congrMul (zabs_ofNat one) (.eqRefl _)).eqTrans (one_mul _))
    (.eqRefl _) price)

theorem estimates_exact (price : Γ ⊢[PRAAx] ratesFit z g D)
    (mat : Γ ⊢[PRAAx] matrixEstimates a L r z b u) :
    Γ ⊢[PRAAx] estimates a L r z (exactRadii b g D) u := by
  have γ := exact_rate hm labels.andE₁ (RationalArgmin.denominator_positive g)
    (RationalRepresentations.represents_self g) price.andE₁
  have vol := exact_rate hm labels.andE₂ hd rep
    (lt_congr ((congrMul (zabs_ofNat one) (.eqRefl z.volumeDen)).eqTrans (one_mul _)).eqSymm
      (.eqRefl _) price.andE₂)
  dsimp only [matrixEstimates] at mat
  ipra_rcases mat as ⟨fill,l,s,conj,orig⟩
  exact .andI fill (.andI l (.andI s (.andI conj (.andI orig (.andI γ vol)))))

theorem at_exact_margins (price : Γ ⊢[PRAAx] ratesFit z g D)
    (mat : Γ ⊢[PRAAx] matrixEstimates a L r z b u)
    (heq : exactRadii b g D = b) : Γ ⊢[PRAAx] estimates a L r z b u := by
  rw [← heq]
  exact estimates_exact a L r z b u g v D hm labels hd rep price mat

#print axioms at_exact_margins
#print axioms rates_necessary
#print axioms estimates_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
