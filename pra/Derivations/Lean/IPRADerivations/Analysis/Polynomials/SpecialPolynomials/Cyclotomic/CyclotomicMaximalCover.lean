import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalTable

/-! # A representative for each maximal label

A repeated label gives two factorizations, one in each direction.
Both right factors are integral at every prime. Distinct labels
may represent the same double coset. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalDoubleCoset
open RationalMatrixTraceAndProjectors (matTrace)
open RationalProjectedEnergy (gramArray translatedArray)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameCount (Y L mask : PTm 2) (N E C P U D b x : PTm n) :=
  maximalCount (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
    mask N P U b (classArgs E C P U D x)

def frameIndex (Y L mask : PTm 2) (N E C P U D b x i : PTm n) :=
  maximalIndex (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
    mask N P U b (classArgs E C P U D x) i

def frameRow (Y L mask : PTm 2) (N E C P U D b x r : PTm n) :=
  maximalRow (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
    mask N P U b (classArgs E C P U D x) r

ipra_subst frameCount [subst_maximalCount,subst_classArgs]
ipra_subst frameIndex [subst_maximalIndex,subst_classArgs]
ipra_subst frameRow [subst_maximalRow,subst_classArgs]

def covered (Y L mask : PTm 2) (N E a C P U D b x i : PTm n) :=
  let idx := frameIndex Y L mask N E C P U D b x
  let j := frameRow Y L mask N E C P U D b x (idx i)
  lt (idx i) (frameCount Y L mask N E C P U D b x) ⋏
    lt j N ⋏ neg (inst2 mask j (classArgs E C P U D x) ≐ zero) ⋏ idx j ≐ idx i ⋏
    classFactor Y L E a C U (two*phi P) D x i j ⋏ classFactor Y L E a C U (two*phi P) D x j i

ipra_subst covered [subst_frameIndex,subst_frameCount,subst_frameRow,subst_classFactor,
  subst_classArgs,subst_inst2,phi]

theorem frame_count (Y L mask : PTm 2) (N E C P U D b x : PTm n) :
    Γ ⊢[PRAAx] le (frameCount Y L mask N E C P U D b x) (pw (succ (b+b)) (num 4*phi P*(U*U))) :=
  maximal_count _ _ mask N P U b _

theorem maximal_cover (Y L mask : PTm 2) (N E a C P U D R w b x i : PTm n)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (ht : Γ ⊢[PRAAx] matTrace (basisTraceGram E C (two*phi P)) (two*phi P) ≐ natCode w)
    (cap : Γ ⊢[PRAAx] le (R*(R*((U*(two*phi P))*(U*w)))) (b*b))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero)) :
    Γ ⊢[PRAAx] covered Y L mask N E a C P U D b x i := by
  let G := gramArray (readRow Y)
  let Z := translatedArray (readRow Y) (patchProgram Y L)
  have s := table_pairs o t hf ht cap
  have bound := maximal_index G Z mask N P U b _ i hi ai
  ipra_rcases maximal_row G Z mask N P U b _ _ bound as ⟨hj,aj,eq⟩
  exact .andI bound (.andI hj (.andI aj (.andI eq (.andI
    ((maximal_index_factor o t hf s hi ai hj aj).impE eq.eqSymm)
    ((maximal_index_factor o t hf s hj aj hi ai).impE eq)))))

#print axioms subst_covered
#print axioms frame_count
#print axioms maximal_cover

end LeanProofs.IPRA.Analysis.CyclotomicFrame
