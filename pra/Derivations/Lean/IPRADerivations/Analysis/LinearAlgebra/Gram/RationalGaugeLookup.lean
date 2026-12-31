import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeTransport

/-! # Normalizing a point leaves its class index unchanged

The translated representative can exceed the cutoff of the stable list.
The original isometry and the translated one still pass the comparison
on their own pair, giving equal indices in any stable list. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches Labels Stable code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {F : TransportLevel} {L : PTm 2}

section Comparison

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C U h K S c w p D t j : PTm n}

theorem code_row_test (z : PTm n)
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a (basisTraceGram E C h) U h (fstT j) (sndT j)) :
    Γ ⊢[PRAAx] rowTest codeRows codeIndex E a C U h j z ≐ zero := by
  unfold rowTest
  rw [codeIndex_at]
  exact (isometricPointTest_iff codeRows E a _ U h _ _).iffMpr f

theorem gauge_test (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t) :
    Γ ⊢[PRAAx] pairTest F codeRows codeIndex E a C U h S c w
      (gaugeCode L p (U*h) D K t) (pointCode L D t) z ≐ zero := by
  have alg := basis.andE₂.andE₁.andE₁
  have ok := (gauge_normalized K hp alg f).andE₁
  exact (pairTest_iff F S c basis tr (code_row_test z ok) (coded_test z f)).iffMpr
    (equivalent_of_accepts (gauge_pair z hp alg inc f))

theorem gauge_test_row (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c)
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a (basisTraceGram E C h) U h (fstT j) (sndT j)) :
    let i := gaugeCode codeRows p (U*h) (fstT j) K (sndT j)
    Γ ⊢[PRAAx] pairTest F codeRows codeIndex E a C U h S c w i j z ≐ zero := by
  intro i
  have alg := basis.andE₂.andE₁.andE₁
  have ok := (gauge_normalized K hp alg f).andE₁
  exact (pairTest_iff F S c basis tr (code_row_test z ok) (code_row_test z f)).iffMpr
    (equivalent_of_accepts (gauge_pair_row z hp alg inc f))

end Comparison

variable {M : PRAModel} {x : M.V} {E a C U h K S c w b B y p D t j : PTm 1}

theorem gauge_lookup
    (s : Stable M x (pointRelation F codeRows codeIndex E a C U h S c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F codeRows codeIndex E a C U h S c w) N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (hp : prime p ∈ theory M x)
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (inc : containsPrincipal F (inst1 U y * inst1 h y) K (inst1 c y) ∈ theory M x)
    (f : pointAt L E a C U h y D t ∈ theory M x) :
    let R := pointRelation F codeRows codeIndex E a C U h S c w
    let i := gaugeCode L p (inst1 U y * inst1 h y) D K t
    (code R b y i ≐ code R b y (pointCode L D t)) ∈ theory M x := by
  intro R i
  have hit : Matches M x R y i (pointCode L D t) := by
    unfold Matches
    dsimp only [R,i]
    rw [pointRelation_at]
    unfold pointAt at f
    ipra_derive [hp,basis,tr,inc,f]
    exact gauge_test y hp basis tr inc f
  exact (s.code_iff (Labels.symmetricOnSelf labels) (s.self hit) (point_matches labels f)).mp hit

theorem gauge_lookup_row
    (s : Stable M x (pointRelation F codeRows codeIndex E a C U h S c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F codeRows codeIndex E a C U h S c w) N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (hp : prime p ∈ theory M x)
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (inc : containsPrincipal F (inst1 U y * inst1 h y) K (inst1 c y) ∈ theory M x)
    (f : activeRow M x (isometricMask codeRows codeIndex E a C U h) y j) :
    let R := pointRelation F codeRows codeIndex E a C U h S c w
    let i := gaugeCode codeRows p (inst1 U y * inst1 h y) (fstT j) K (sndT j)
    (code R b y i ≐ code R b y j) ∈ theory M x := by
  intro R i
  have self : Matches M x R y j j := by
    refine ((labels (succ j)).self_iff ?_).mpr f
    ipra_derive []
    exact Order.lt_succ_of_le (le_refl _)
  have hit : Matches M x R y i j := by
    unfold Matches
    dsimp only [R,i]
    rw [pointRelation_at]
    unfold activeRow at f
    ipra_derive [hp,basis,tr,inc,f]
    exact gauge_test_row y hp basis tr inc ((codeMask_iff E a C U h j y).iffMp f)
  exact (s.code_iff (Labels.symmetricOnSelf labels) (s.self hit) self).mp hit

#print axioms code_row_test
#print axioms gauge_test
#print axioms gauge_test_row
#print axioms gauge_lookup
#print axioms gauge_lookup_row

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
