import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelQuotient

/-! # Representatives with principal transitions in both directions

The representative of a retained row is a retained row of the
same refined index. Different indices may still describe the same
geometric class. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalDoubleCoset
open RationalProjectedEnergy (gramArray translatedArray)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram)

def levelCovered (Y L mask : PTm 2) (N E a C P U D b K x i : PTm n) :=
  let idx := levelIndex Y L mask N E C P U D b K x
  let j := levelRow Y L mask N E C P U D b K x (idx i)
  let fac := levelFactor Y L E a C U (two*phi P) D K x
  lt (idx i) (levelCount Y L mask N E C P U D b K x) ⋏
    lt j N ⋏ neg (inst2 mask j (classArgs E C P U D x) ≐ zero) ⋏ idx j ≐ idx i ⋏
    fac i j ⋏ fac j i

ipra_subst levelCovered [subst_levelIndex,subst_levelCount,subst_levelRow,subst_levelFactor,
  subst_classArgs,subst_inst2,phi]

variable {Y L mask : PTm 2} {N E a C P U D R b K x i j : PTm n}

theorem level_index_factor (hk : Γ ⊢[PRAAx] le one K)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (s : Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero))
    (e : Γ ⊢[PRAAx] levelIndex Y L mask N E C P U D b K x i ≐
      levelIndex Y L mask N E C P U D b K x j) :
    Γ ⊢[PRAAx] levelFactor Y L E a C U (two*phi P) D K x i j := by
  have c := (level_index_iff hk o t hf s hi ai hj aj).iffMp e
  exact .andI ((maximal_index_factor o t hf s hi ai hj aj).impE c.andE₁) c.andE₂

theorem level_cover (Y L mask : PTm 2) (N E a C P U D R w b K x i : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (ht : Γ ⊢[PRAAx] matTrace (basisTraceGram E C (two*phi P)) (two*phi P) ≐ natCode w)
    (cap : Γ ⊢[PRAAx] le (R*(R*((U*(two*phi P))*(U*w)))) (b*b))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero)) :
    Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x i := by
  let key := levelKey Y L mask
  let z := classArgs E C P U D x
  let args := keyData N E C P U D b K x
  have s := table_pairs o t hf ht cap
  have bound := (rep_index mask key N z args i hi ai).andE₁
  ipra_rcases rep_row mask key N z args _ bound as ⟨hj,aj,eq⟩
  exact .andI bound (.andI hj (.andI aj (.andI eq (.andI
    (level_index_factor hk o t hf s hi ai hj aj eq.eqSymm)
    (level_index_factor hk o t hf s hj aj hi ai eq)))))

#print axioms subst_levelCovered
#print axioms level_index_factor
#print axioms level_cover

end LeanProofs.IPRA.Analysis.CyclotomicFrame
