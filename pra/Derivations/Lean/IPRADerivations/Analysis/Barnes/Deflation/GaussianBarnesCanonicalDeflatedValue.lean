import IPRADerivations.Analysis.Barnes.Deflation.GaussianBarnesCanonicalDeflatedFactor
import IPRADerivations.Analysis.Barnes.Deflation.GaussianBarnesCanonicalDeflatedHead
import IPRADerivations.Analysis.Barnes.Deflation.GaussianBarnesCanonicalValueZeros
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Exact local factorization of the original canonical Barnes value

The factor at m is extracted from the original finite head using its
actual internal index. The remaining original ranges, the deflated row,
the prefactor and the cofinal exponential tail give a regular and apart
name on the closed half-unit disk about -m.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDeflatedValue

open_ipra
open GaussianBarnesCanonicalFactor (source)
open GaussianBarnesCanonicalDeflatedFactor (translatedPower)
open GaussianBarnesCanonicalDeflatedHead (neighborhood center_index_bound)
open GaussianBarnesCanonicalLogSchedule (initial initial_radius)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianGammaCompactCutoffAlignment (cross_data_congr)
open GaussianNameReciprocal (apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "H" => GaussianBarnesCanonicalHead.nameF
local notation "Hd" => GaussianBarnesCanonicalHead.data
local notation "F" => GaussianBarnesCanonicalFactor.nameF
local notation "Fd" => GaussianBarnesCanonicalFactor.data
local notation "U" => GaussianBarnesCanonicalDeflatedFactor.nameF
local notation "Ud" => GaussianBarnesCanonicalDeflatedFactor.data
local notation "S" => GaussianBarnesCanonicalDeflatedHead.nameF
local notation "Sd" => GaussianBarnesCanonicalDeflatedHead.data
local notation "P" => GaussianBarnesCanonicalPrefactor.nameF
local notation "Pd" => GaussianBarnesCanonicalPrefactor.data
local notation "T" => GaussianBarnesCanonicalTailExponential.nameF
local notation "Td" => GaussianBarnesCanonicalTailExponential.data

def headCoefficientF : PR 2 := multiplyF U S
def headCoefficientData (z R B m r : PTm n) : PTm n := multiplyData U S (Ud z R B m) (Sd z R B m r)
def remainingLength (R m : PTm n) : PTm n := monus (initial R) m
def outerF : PR 2 := multiplyF P T
def outerData (z R B : PTm n) : PTm n := multiplyData P T (Pd z B) (Td z R B)

def nameF : PR 2 := multiplyF headCoefficientF outerF
def data (z R B m : PTm n) : PTm n :=
  multiplyData headCoefficientF outerF (headCoefficientData z R B m (remainingLength R m)) (outerData z R B)
def factorizedF : PR 2 := multiplyF constantF nameF
def factorizedData (z R B m : PTm n) : PTm n := multiplyData constantF nameF (translatedPower z B m) (data z R B m)

def height (z R B m : PTm n) : PTm n :=
  GaussianNamedProductApartness.height
    (GaussianNamedProductApartness.height (GaussianBarnesCanonicalDeflatedFactor.height R m)
      (GaussianBarnesCanonicalDeflatedHead.height R B m (remainingLength R m)))
    (GaussianNamedProductApartness.height (GaussianBarnesCanonicalPrefactorInverse.height z B)
      (GaussianBarnesCanonicalTailApartness.height R))

private theorem head_source (z R B m : PTm n) (h : Γ ⊢[PRAAx] source z R B m) :
    Γ ⊢[PRAAx] GaussianBarnesCanonicalHead.source z R B := .andI h.andE₁ h.andE₂.andE₂

private theorem prefix_split (z R B m : PTm n) (hs : Γ ⊢[PRAAx] source z R B m) :
    Γ ⊢[PRAAx] crossEquivalent H (multiplyF H F) (Hd z R B zero m)
      (multiplyData H F (Hd z R B zero (pred m)) (Fd z R B m)) := by
  have e : Γ ⊢[PRAAx] m ≐ succ (pred m) := AnalyticNumberTheory.PNTStageStep.pos_of_one_le hs.andE₂.andE₁
  have fi : Γ ⊢[PRAAx] succ (zero + pred m) ≐ m := (congrSucc (zero_add (pred m))).eqTrans e.eqSymm
  exact cross_data_congr H (multiplyF H F) _ _ _ _
    (by ipra_congr (Hd (var 0) (var 1) (var 2) zero (var 3) : PTm 4) with [.eqRefl z, .eqRefl R, .eqRefl B, e.eqSymm])
    (by ipra_congr (multiplyData H F (var 0) (Fd (var 1) (var 2) (var 3) (var 4)) : PTm 5)
          with [.eqRefl _, .eqRefl z, .eqRefl R, .eqRefl B, fi])
    (GaussianBarnesCanonicalHead.append_cross z R B zero (pred m) (head_source z R B m hs))

theorem head_coefficient_regular (z R B m r : PTm n) (h : Γ ⊢[PRAAx] source z R B m) :
    Γ ⊢[PRAAx] pointCN headCoefficientF (headCoefficientData z R B m r) :=
  multiply_fast U S _ _ (GaussianBarnesCanonicalDeflatedFactor.regular z R B m h)
    (GaussianBarnesCanonicalDeflatedHead.regular z R B m r h)

theorem head_factorization (z R B m r : PTm n) (hs : Γ ⊢[PRAAx] source z R B m) :
    Γ ⊢[PRAAx] crossEquivalent H (multiplyF constantF headCoefficientF) (Hd z R B zero (m+r))
      (multiplyData constantF headCoefficientF (translatedPower z B m) (headCoefficientData z R B m r)) := by
  have hh := head_source z R B m hs
  have cut := cross_data_congr H (multiplyF H H) _ _ _ _ (.eqRefl _)
    (by ipra_congr (multiplyData H H (var 0) (Hd (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
          with [.eqRefl _, .eqRefl z, .eqRefl R, .eqRefl B, zero_add m, .eqRefl r])
    (GaussianBarnesCanonicalHeadSplit.split_cross z R B zero m r hh)
  have hfac := GaussianBarnesCanonicalDeflatedFactor.factor_cross z R B m hs
  dsimp only [GaussianBarnesCanonicalDeflatedFactor.factorizedF,
    GaussianBarnesCanonicalDeflatedFactor.factorizedData] at hfac
  dsimp only [headCoefficientF, headCoefficientData,
    GaussianBarnesCanonicalDeflatedHead.nameF, GaussianBarnesCanonicalDeflatedHead.data]
  ipra_name_ring with [GaussianBarnesCanonicalHead.regular z R B zero (pred m) hh,
    GaussianBarnesCanonicalHead.regular z R B zero m hh,
    GaussianBarnesCanonicalHead.regular z R B m r hh,
    GaussianBarnesCanonicalFactor.regular z R B m hs,
    GaussianBarnesCanonicalDeflatedFactor.regular z R B m hs,
    cut, prefix_split z R B m hs, hfac]

theorem regular (z R B m : PTm n) (h : Γ ⊢[PRAAx] source z R B m) :
    Γ ⊢[PRAAx] pointCN nameF (data z R B m) :=
  multiply_fast headCoefficientF outerF _ _ (head_coefficient_regular z R B m (remainingLength R m) h)
    (multiply_fast P T _ _ (GaussianBarnesCanonicalPrefactor.regular z B)
      (GaussianBarnesCanonicalTailExponential.regular z R B (head_source z R B m h)))

theorem original_apart (z R B m : PTm n) (h : Γ ⊢[PRAAx] source z R B m)
    (hn : Γ ⊢[PRAAx] neighborhood z B m) : Γ ⊢[PRAAx] apart nameF (height z R B m) (data z R B m) := by
  let r := remainingLength R m
  have hh := head_source z R B m h
  have hp := GaussianBarnesCanonicalPrefactor.regular (Γ := Γ) z B
  have ht := GaussianBarnesCanonicalTailExponential.regular z R B hh
  have a := GaussianNamedProductApartness.original_apart U S (Ud z R B m) (Sd z R B m r) _ _
    (GaussianBarnesCanonicalDeflatedFactor.regular z R B m h) (GaussianBarnesCanonicalDeflatedHead.regular z R B m r h)
    (GaussianBarnesCanonicalDeflatedFactor.original_apart z R B m h) (GaussianBarnesCanonicalDeflatedHead.original_apart z R B m r h hn)
  have b := GaussianNamedProductApartness.original_apart P T (Pd z B) (Td z R B) _ _ hp ht
    (GaussianBarnesCanonicalPrefactorInverse.apart z B) (GaussianBarnesCanonicalTailApartness.original_apart z R B hh)
  exact GaussianNamedProductApartness.original_apart headCoefficientF outerF _ _ _ _
    (head_coefficient_regular z R B m r h) (multiply_fast P T _ _ hp ht) a b

theorem original_factorization (z R B m : PTm n) (hs : Γ ⊢[PRAAx] source z R B m)
    (hn : Γ ⊢[PRAAx] neighborhood z B m) :
    Γ ⊢[PRAAx] crossEquivalent GaussianBarnesCanonicalValue.nameF factorizedF
      (GaussianBarnesCanonicalValue.data z R B) (factorizedData z R B m) := by
  let r := remainingLength R m
  have hh := head_source z R B m hs
  have hr : Γ ⊢[PRAAx] le R (initial R) :=
    le_trans (le_congr (one_mul R) (.eqRefl _) (mul_le_mul_right R (le_succ_self one))) (initial_radius R)
  have e : Γ ⊢[PRAAx] initial R ≐ m+r := eq_add_of_le (le_trans (center_index_bound z R B m hs hn) hr)
  have head := cross_data_congr H (multiplyF constantF headCoefficientF) _ _ _ _
    (by ipra_congr (Hd (var 0) (var 1) (var 2) zero (var 3) : PTm 4) with [.eqRefl z, .eqRefl R, .eqRefl B, e.eqSymm])
    (.eqRefl _) (head_factorization z R B m r hs)
  dsimp only [GaussianBarnesCanonicalValue.nameF, GaussianBarnesCanonicalValue.data,
    GaussianBarnesCanonicalValue.prefixF, GaussianBarnesCanonicalValue.prefixData,
    GaussianBarnesCanonicalHead.headData,
    factorizedF, factorizedData, nameF, data, outerF, outerData]
  ipra_name_ring with [GaussianBarnesCanonicalPrefactor.regular (Γ := Γ) z B,
    GaussianBarnesCanonicalTailExponential.regular z R B hh,
    GaussianBarnesCanonicalHead.regular z R B zero (initial R) hh,
    head_coefficient_regular z R B m r hs, head]

theorem actual_Barnes_value_local_deflation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (let z := var 0
     let R := var 1
     let B := var 2
     let m := var 3
     (source z R B m ⋏ neighborhood z B m) ⟶
       (crossEquivalent GaussianBarnesCanonicalValue.nameF factorizedF
        (GaussianBarnesCanonicalValue.data z R B) (factorizedData z R B m) ⋏
       apart nameF (height z R B m) (data z R B m))) :=
  closeUniv 4 (.impI (.andI (original_factorization _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂)
    (original_apart _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDeflatedValue
