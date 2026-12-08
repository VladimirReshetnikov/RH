import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleClassSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# The scheduled class sum as a head and a tail

`PrimeWindowTowerScheduleClassSum.classSum M e J H N g ρ a j` is the sum over the indices
`i < X`, `X = cutoffX M e J N g ρ`, of the sampled von Mangoldt weight at the integer `i + 1`
times the scaled indicator of the class one modulo `M^e`.

* `sum_cut`: for an arbitrary body `f` and `m ≤ X`,

      sum f X x = sum f m x + sum (offB f) (X - m) (pairT m x),

  where the summand of the second sum at the index `i` is the summand of `f` at `m + i`
  (`tail_summand`). This is `GaussianRationalMatrixFiniteSums.sum_split` with the cut written as
  an inequality.
* `classData`: the packed parameter of the scheduled class sum at a vertex `(a, j)`.
* `classHead M e J H N g ρ a j m`: the sum of the first `m` summands;
  `classTail M e J H N g ρ a j m`: the sum of the summands with the indices `m ≤ i < X`.
* `class_sum_split`: `classSum = classHead + classTail` for `m ≤ X`.
* `class_tail_summand`: the summand of the tail at the index `i` is
  `entryWeight … (m + i + 1) · progressionValue (M^e) (m + i + 1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qadd qmul)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open PrimeRemainderComplexFiniteEuler (entryWeight weightBody weightData)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeWindowTowerClassSum (progression_entry)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerScheduleClassSum (beta characterC classSum clockFloorK cutoffX precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A finite sum cut at `m ≤ X`.** -/
theorem sum_cut (f : PTm 2) (m X x : PTm n) (hm : Γ ⊢[PRAAx] le m X) :
    Γ ⊢[PRAAx] sum f X x ≐ qadd (sum f m x) (sum (offB f) (monus X m) (pairT m x)) :=
  (sum_index_congr f (eq_add_of_le hm) (.eqRefl x)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split f m (monus X m) x)

/-- **A summand of the tail.** -/
theorem tail_summand (f : PTm 2) (m i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB f) i (pairT m x) ≐ inst2 f (m+i) x :=
  inst2_offB_pair f i m x

/-- The packed parameter of the scheduled class sum at the vertex `(a, j)`. -/
def classData (M e J H N g ρ a j : PTm n) : PTm n :=
  parameters (pw M e) (characterC M e J H N g ρ)
    (weightData (precision M e J H N g ρ)
      (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) a
        (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))
      (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
      (unit (beta M e J N g ρ)))

/-- The sum of the first `m` summands of the scheduled class sum. -/
def classHead (M e J H N g ρ a j m : PTm n) : PTm n :=
  sum (progressionBody weightBody) m (classData M e J H N g ρ a j)

/-- The sum of the summands of the scheduled class sum with the indices `m ≤ i < X`. -/
def classTail (M e J H N g ρ a j m : PTm n) : PTm n :=
  sum (offB (progressionBody weightBody)) (monus (cutoffX M e J N g ρ) m)
    (pairT m (classData M e J H N g ρ a j))

/-- **The scheduled class sum is its head plus its tail.** -/
theorem class_sum_split (M e J H N g ρ a j m : PTm n)
    (hm : Γ ⊢[PRAAx] le m (cutoffX M e J N g ρ)) :
    Γ ⊢[PRAAx] classSum M e J H N g ρ a j ≐
      qadd (classHead M e J H N g ρ a j m) (classTail M e J H N g ρ a j m) :=
  sum_cut (progressionBody weightBody) m (cutoffX M e J N g ρ) (classData M e J H N g ρ a j) hm

/-- **A summand of the tail of the scheduled class sum.** The summand with the index `i` is the
sampled von Mangoldt weight at the integer `m + i + 1` times the scaled indicator of the class one
modulo `M^e` at that integer. -/
theorem class_tail_summand (M e J H N g ρ a j m i : PTm n) :
    Γ ⊢[PRAAx]
      inst2 (offB (progressionBody weightBody)) i (pairT m (classData M e J H N g ρ a j)) ≐
        qmul
          (entryWeight (precision M e J H N g ρ)
            (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ)
              (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j
              (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))
            (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
            (unit (beta M e J N g ρ)) (succ (m+i)))
          (progressionValue (pw M e) (succ (m+i))) :=
  (tail_summand (progressionBody weightBody) m i (classData M e J H N g ρ a j)).eqTrans
    (progression_entry (pw M e) (characterC M e J H N g ρ) (precision M e J H N g ρ) _
      (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
      (unit (beta M e J N g ρ)) (m+i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferSplit
