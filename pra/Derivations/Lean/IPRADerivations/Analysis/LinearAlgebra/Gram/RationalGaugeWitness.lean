import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeLookup
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointWitness

/-! # The computed transport to a normalized representative

The bound on the size of a class list need not control the
size of a new representative. Run the comparison on the actual pair of
rows. At the chosen prime both the new point and the change of frame
are equal as matrices to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra (matEq matEq_symm identityMat)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalNormRows (levelData)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q N A B J T R j l : PTm n}

section Row

variable {E a C U h K S w : PTm n}

theorem free_principal
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R) (pos : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] containsPrincipal (.rows threeMarks) (U*h) (p*q*N) (levelData p q N U h B T) := by
  unfold freeData at s
  ipra_rcases s as ⟨_,hp,hq,_,hn,ab,jt,_⟩
  exact .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (le_trans Common.one_le_two hp.andE₁) (le_trans Common.one_le_two hq.andE₁))
    (le_trans Common.one_le_two hn.andE₁)) (RationalNormRows.factor_level pos ab jt)

theorem gauge_witness (z : PTm n) (hp : Γ ⊢[PRAAx] prime l)
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (inc : Γ ⊢[PRAAx] containsPrincipal (.rows threeMarks) (U*h) K (levelData p q N U h B T))
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a (basisTraceGram E C h) U h (fstT j) (sndT j)) :
    let m := U*h
    let γ := gaugeMatrix codeRows l m (fstT j) (sndT j)
    let i := gaugeCode codeRows l m (fstT j) K (sndT j)
    let c := levelData p q N U h B T
    let W := pairWitness (.rows threeMarks) codeRows codeIndex E a C U h S c w i j z
    Γ ⊢[PRAAx] pairTest (.rows threeMarks) codeRows codeIndex E a C U h S c w i j z ≐ zero ⋏
      matEq γ W m m ⋏ matEq (point codeRows l (fstT i) m (sndT i)) (identityMat m) m m ⋏
      matEq (pairChange codeRows codeIndex l m W i j z) (identityMat m) m m := by
  intro m γ i c W
  have alg := s.andE₁.andE₂.andE₁.andE₁
  have norm := gauge_normalized K hp alg f
  have recov := witness_of_accepted s cap tr (code_row_test z norm.andE₁)
    (code_row_test z f) (gauge_pair_row (S := S) z hp alg inc f)
  exact .andI recov.andE₁ (.andI recov.andE₂ (.andI norm.andE₂
    (gauge_change_at K z hp alg f (matEq_symm recov.andE₂))))

end Row

variable {E a C U h S c w : PTm 1} {z : PTm n}

theorem pointWitness_gauge (hp : Γ ⊢[PRAAx] prime l)
    (data : Γ ⊢[PRAAx] freeData (inst1 E z) (inst1 a z) (inst1 C z) (inst1 h z) p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le (inst1 U z) R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)) (inst1 h z)
      ≐ natCode (inst1 w z))
    (rows : inst1 c z = levelData p q N (inst1 U z) (inst1 h z) B T)
    (pos : Γ ⊢[PRAAx] le one (inst1 U z))
    (f : Γ ⊢[PRAAx] neg (inst2 (isometricMask codeRows codeIndex E a C U h) j z ≐ zero)) :
    let m := inst1 U z * inst1 h z
    let γ := gaugeMatrix codeRows l m (fstT j) (sndT j)
    let i := gaugeCode codeRows l m (fstT j) (p*q*N) (sndT j)
    let W := inst3 (pointWitness (.rows threeMarks) codeRows codeIndex E a C U h S c w) i j z
    let D := pointRelation (.rows threeMarks) codeRows codeIndex E a C U h S c w
    Γ ⊢[PRAAx] inst3 D i j z ≐ zero ⋏ matEq γ W m m ⋏
      matEq (point codeRows l (fstT i) m (sndT i)) (identityMat m) m m ⋏
      matEq (pairChange codeRows codeIndex l m W i j z) (identityMat m) m m := by
  dsimp only
  simp only [pointRelation_at,pointWitness_at,rows]
  exact gauge_witness z hp data cap tr (free_principal data pos) ((codeMask_iff E a C U h j z).iffMp f)

#print axioms free_principal
#print axioms gauge_witness
#print axioms pointWitness_gauge

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
