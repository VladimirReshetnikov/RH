import IPRADerivations.Algebra.DividedPowers.ThetaMotionCoordinates
import IPRADerivations.Algebra.DividedPowers.CurveThetaRestriction

/-! # Two cleared coordinates on the original curve history

Run the theta test two rows beyond the history index. After obtaining
the velocity equation, keep the first N+1 entries of the coordinates
and of each polynomial evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_below_succ_of_through
  same_through_sequence_congr)
open Coefficients ThetaCoordinates

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_y_through (q F R S a b N i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] sameThrough (sequence readY (succ N) (curveHistory q F R S a b N))
      (sequence readY (succ i) (curveHistory q F R S a b i)) i :=
  same_through_sequence_congr readY readY _ _ _ _ _ (Common.lt_succ_of_le hi)
    (Common.lt_succ_of_le (le_refl _)) (readY_through (curve_history_through q F R S a b N i hi))

variable [ModularCoefficients] (c : TableContext Γ)

theorem of_table_rescale_long (M z : PTm n) {X Y : PTm n}
    (hm : Γ ⊢[PRAAx] le c.N M) (eq : ofTable c X = ofTable c Y) :
    ofTable c (jetRescale c.q c.F c.R c.S M z X) =
      ofTable c (jetRescale c.q c.F c.R c.S c.N z Y) :=
  (of_table_sequence_long c _ M _ hm).trans (congrArg (rescaleHom c z) eq)

theorem curve_theta_coordinates (a z k m P e w : PTm n)
    (inv : let b := atLength c (succ c.N)
           constantTable b w * constantTable b z = 1)
    (test : let C := atLength c (succ (succ c.N))
            curveThetaTest C a (coeffZero c.q c.F) z k m P (constantTable C e)) :
    let N := succ c.N
    let b := atLength c N
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let x := sequence readX N H
    let y := sequence readY N H
    let Z := jetRescale c.q c.F c.R c.S N z
    let E j Q := ofTable b (tableTaylor c.q c.F c.R c.S N j x Q)
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let ddP := polyDerivative c.q c.F (succ m) dP
    cleared (constantTable b a) (tableScalar b k) (constantTable b e) (constantTable b w)
      (ofTable b x) (ofTable b y) (ofTable b (Z x)) (ofTable b (Z y))
      (E (succ (succ (succ m))) P) (E (succ (succ m)) dP) (E (succ m) ddP)
      (E m (polyDerivative c.q c.F m ddP)) := by
  intro N b H x y Z E dP ddP
  let C := atLength c (succ N)
  let β := coeffZero c.q c.F
  let L := curveHistory c.q c.F c.R c.S a β C.N
  let u := sequence readX (succ C.N) L
  let v := sequence readY (succ C.N) L
  let R := jetRescale c.q c.F c.R c.S (succ C.N) z
  have move := curve_motion C a β
  have key := theta_motion_coordinates b a z k m P e w u v (R u) (R v)
    inv ⟨move, motion_rescale C z move, test⟩
  have hi : Γ ⊢[PRAAx] le c.N C.N := le_trans (le_succ_self _) (le_succ_self _)
  have live : Γ ⊢[PRAAx] le N (succ C.N) := Common.succ_le_succ hi
  have sx : Γ ⊢[PRAAx] sameThrough u x c.N :=
    curve_x_through c.q c.F c.R c.S a β C.N c.N hi
  have sy : Γ ⊢[PRAAx] sameThrough v y c.N :=
    curve_y_through c.q c.F c.R c.S a β C.N c.N hi
  have hx := of_table_prefix b u x (same_below_succ_of_through sx)
  have hy := of_table_prefix b v y (same_below_succ_of_through sy)
  have hX : ofTable b (R u) = ofTable b (Z x) := of_table_rescale_long b _ z live hx
  have hY : ofTable b (R v) = ofTable b (Z y) := of_table_rescale_long b _ z live hy
  have ev (j Q : PTm n) :
      ofTable b (tableTaylor c.q c.F c.R c.S C.N j u Q) = E j Q :=
    of_table_prefix b _ _ (same_below_succ_of_through
      (table_taylor_agree c.q c.F c.R c.S C.N N j u x Q c.N
        (Common.lt_succ_of_le (le_succ_self _)) (Common.lt_succ_of_le (le_refl _)) sx))
  rw [← hx, ← hy, ← hX, ← hY, ← ev _ P, ← ev _ dP, ← ev _ ddP,
    ← ev _ (polyDerivative c.q c.F m ddP)]
  exact key

#print axioms curve_y_through
#print axioms of_table_rescale_long
#print axioms curve_theta_coordinates

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
