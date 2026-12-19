/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Baptiste Tristan
-/
import SampCert.DifferentialPrivacy.Queries.ParHistogram.Code
import SampCert.DifferentialPrivacy.Queries.Histogram.Properties
import SampCert.DifferentialPrivacy.Sensitivity
import SampCert.DifferentialPrivacy.Abstract

/-!
# ``privParHistogram`` Properties

This file proves abstract differential privacy for the parallel noised histogram.
-/

open Classical Nat Int Real

noncomputable section

namespace SLang

variable {T : Type}
variable [dps : DPPar T]
variable [dpn : DPNoise dps.toDPSystem]

variable (numBins : ℕ+)
variable (B : Bins T numBins)

variable (ε₁ ε₂ : ℕ+) (ε : NNReal)

-- One-step unfoldings of `privParNoisedHistogramAux`, proved by `rfl`.
-- Generating its equation lemmas (as `unfold` and `simp` do) times out.
lemma privParNoisedHistogramAux_zero (Hn : 0 < (numBins : ℕ)) :
    privParNoisedHistogramAux numBins B ε₁ ε₂ 0 Hn =
      privPostProcess
        (privParCompose
          (privParNoisedBinCount numBins B ε₁ ε₂ ⟨0, Hn⟩)
          (privConst (emptyHistogram numBins B))
          (B.bin · = ⟨0, Hn⟩))
        (fun z => setCount numBins B z.2 ⟨0, Hn⟩ z.1) := rfl

lemma privParNoisedHistogramAux_succ (n : ℕ) (Hn : n + 1 < (numBins : ℕ)) :
    privParNoisedHistogramAux numBins B ε₁ ε₂ (n + 1) Hn =
      privPostProcess
        (privParCompose
          (privParNoisedBinCount numBins B ε₁ ε₂ ⟨n + 1, Hn⟩)
          (privParNoisedHistogramAux numBins B ε₁ ε₂ n (Nat.lt_of_succ_lt Hn))
          (B.bin · = ⟨n + 1, Hn⟩))
        (fun z => setCount numBins B z.2 ⟨n + 1, Hn⟩ z.1) := rfl

/--
DP bound for a noised bin count
-/
lemma privParNoisedBinCount_DP (HN_bin : dpn.noise_priv ε₁ ε₂ ε) (b : Fin numBins) :
  dps.prop (privParNoisedBinCount numBins B ε₁ ε₂ b) ε := by
  unfold privParNoisedBinCount
  apply dpn.noise_prop HN_bin
  apply exactBinCount_sensitivity


lemma privParNoisedHistogramAux_DP (HN_bin : dpn.noise_priv ε₁ ε₂ ε) (n : ℕ) (Hn : n < numBins) :
    dps.prop (privParNoisedHistogramAux numBins B ε₁ ε₂ n Hn) ε := by
  induction n
  · rw [privParNoisedHistogramAux_zero]
    simp
    apply dps.postprocess_prop
    apply (@DPPar.prop_par _ _ _ _ _ _ ε 0)
    · symm
      apply max_eq_left
      apply _root_.zero_le
    · simp [privParNoisedBinCount]
      apply dpn.noise_prop HN_bin
      apply exactBinCount_sensitivity
    · apply dps.const_prop
      rfl
  · rename_i _ IH
    rw [privParNoisedHistogramAux_succ]
    apply dps.postprocess_prop
    apply DPPar.prop_par ?arithmetic
    · apply privParNoisedBinCount_DP
      apply HN_bin
    · apply IH
    case arithmetic => simp


/--
DP bound for a noised histogram
-/
lemma privParNoisedHistogram_DP (HN_bin : dpn.noise_priv ε₁ ε₂ ε) :
  dps.prop (privParNoisedHistogram numBins B ε₁ ε₂) ε := by
  unfold privParNoisedHistogram
  apply (DPSystem_prop_ext _ ?HEq ?Hdp)
  case Hdp => apply privParNoisedHistogramAux_DP; apply HN_bin
  case HEq => simp
