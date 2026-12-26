window.GREEN_V6_DATA = {
  "schemaVersion": 1,
  "revision": 6,
  "title": "RH Revision 6 \u2014 Exact Theta Tail Countermodel & Coupled Moebius-Trapezoid Certificate",
  "environment": {
    "python": "3.14.11",
    "platform": "Linux-7.3.7+kali.3-amd64-x86_64-with-glibc2.43",
    "flint_dps": 50,
    "mpmath_dps": 50
  },
  "constants": {
    "b": 0.25,
    "max_abs_chi_deriv1": 2.0,
    "max_abs_chi_deriv2": 9.838877959871937,
    "c1_const": 0.475,
    "c2_const": 13.0,
    "c3_const": 76.19438979935968,
    "R0_green_estimate": 174.4092416828625,
    "margin_b": 2.4294209080331066e-46
  },
  "theta_asymptotics": [
    {
      "t": 1.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 5.877179457469748,
      "pR_err_over_exp_neg2t": 1.0208978717459591,
      "pR1_err_over_exp_neg2t": 2.1828465692782535,
      "pR2_err_over_exp_neg2t": 4.968872593980119,
      "bound_ok": true
    },
    {
      "t": 2.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.228238390513384,
      "pR_err_over_exp_neg2t": 0.9633542622765994,
      "pR1_err_over_exp_neg2t": 1.9437063795113378,
      "pR2_err_over_exp_neg2t": 3.956004014354559,
      "bound_ok": true
    },
    {
      "t": 5.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.283049107390299,
      "pR_err_over_exp_neg2t": 0.9549500800076289,
      "pR1_err_over_exp_neg2t": 1.9099424696139773,
      "pR2_err_over_exp_neg2t": 3.820049049186624,
      "bound_ok": true
    },
    {
      "t": 10.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.283185300996125,
      "pR_err_over_exp_neg2t": 0.0,
      "pR1_err_over_exp_neg2t": 0.0,
      "pR2_err_over_exp_neg2t": 0.0,
      "bound_ok": true
    },
    {
      "t": 20.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.283185307179586,
      "pR_err_over_exp_neg2t": 0.0,
      "pR1_err_over_exp_neg2t": 0.0,
      "pR2_err_over_exp_neg2t": 0.0,
      "bound_ok": true
    },
    {
      "t": 50.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.283185307179586,
      "pR_err_over_exp_neg2t": 0.0,
      "pR1_err_over_exp_neg2t": 0.0,
      "pR2_err_over_exp_neg2t": 0.0,
      "bound_ok": true
    },
    {
      "t": 100.0,
      "hTheta_ge_3": true,
      "hTheta_mid": 6.283185307179586,
      "pR_err_over_exp_neg2t": 0.0,
      "pR1_err_over_exp_neg2t": 0.0,
      "pR2_err_over_exp_neg2t": 0.0,
      "bound_ok": true
    }
  ],
  "gluing_checks": [
    {
      "R": 2.0,
      "min_qR_times_R": 0.9384236063779811,
      "max_qR": 5.416282933912948,
      "max_abs_qR1_times_R": 20.83969574328053,
      "min_P": 19.788066322567744,
      "min_T_minus_27t": 22.61028833953081,
      "P_gt_0": true,
      "T_gt_27t": true
    },
    {
      "R": 3.0,
      "min_qR_times_R": 0.943737436507453,
      "max_qR": 5.850545738924904,
      "max_abs_qR1_times_R": 23.293370393343338,
      "min_P": 19.907982219225495,
      "min_T_minus_27t": 37.18969258928739,
      "P_gt_0": true,
      "T_gt_27t": true
    },
    {
      "R": 5.0,
      "min_qR_times_R": 0.9452517650634789,
      "max_qR": 6.313875031379189,
      "max_abs_qR1_times_R": 25.840250236980616,
      "min_P": 19.986379917820074,
      "min_T_minus_27t": 63.026765783892955,
      "P_gt_0": true,
      "T_gt_27t": true
    },
    {
      "R": 100.0,
      "min_qR_times_R": 0.9533195356571909,
      "max_qR": 7.379518787135524,
      "max_abs_qR1_times_R": 31.60904197369713,
      "min_P": 19.999999999999993,
      "min_T_minus_27t": 1297.9999999999986,
      "P_gt_0": true,
      "T_gt_27t": true
    }
  ],
  "fourier_tail_checks": [
    {
      "R": 0.5,
      "tail_integral": 0.04075093584530481,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 44.224634821979436
    },
    {
      "R": 1.0,
      "tail_integral": 1.876518167898106e-05,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 40.887850008696624
    },
    {
      "R": 1.5,
      "tail_integral": 7.992900969105042e-11,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 35.517201667372426
    },
    {
      "R": 2.0,
      "tail_integral": 2.748114519532277e-18,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 28.05353206191617
    },
    {
      "R": 2.5,
      "tail_integral": 7.139687090228018e-28,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 18.468176413663187
    },
    {
      "R": 3.0,
      "tail_integral": 1.348251104251921e-39,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": false,
      "log10_ratio": 6.744268019874033
    },
    {
      "R": 4.0,
      "tail_integral": 1.689812216563165e-69,
      "margin_b": 2.4294209080331066e-46,
      "strictly_below_margin": true,
      "log10_ratio": -23.15766431924874
    }
  ],
  "moebius_box_preconditioning": [
    {
      "sigma": 0.6,
      "t": 14.134725,
      "delta": 0.001,
      "N": 40,
      "H": 20,
      "X_coupled": 80,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": true,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": false,
      "box_re_MmidZ_pass": false,
      "box_coupled_re_pass": false,
      "box_coupled_mod_pass": false,
      "box_mod_Z_margin": 0.010169314016820863,
      "box_re_MZ_margin_norm": 0.030451332597294822,
      "box_coupled_mod_margin": -1.674449814405522
    },
    {
      "sigma": 0.6,
      "t": 14.134725,
      "delta": 0.01,
      "N": 40,
      "H": 20,
      "X_coupled": 80,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": false,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": false,
      "box_re_MmidZ_pass": false,
      "box_coupled_re_pass": false,
      "box_coupled_mod_pass": false,
      "box_mod_Z_margin": 0.17818660245393403,
      "box_re_MZ_margin_norm": 0.032361689052777365,
      "box_coupled_mod_margin": -1.6169862979337186
    },
    {
      "sigma": 0.7,
      "t": 14.134725,
      "delta": 0.01,
      "N": 40,
      "H": 20,
      "X_coupled": 80,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": false,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": false,
      "box_re_MmidZ_pass": false,
      "box_coupled_re_pass": false,
      "box_coupled_mod_pass": false,
      "box_mod_Z_margin": 0.17869299357698765,
      "box_re_MZ_margin_norm": 0.12006694833689835,
      "box_coupled_mod_margin": -0.82929388835973
    },
    {
      "sigma": 0.7,
      "t": 21.02204,
      "delta": 0.005,
      "N": 50,
      "H": 25,
      "X_coupled": 100,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": true,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": true,
      "box_re_MmidZ_pass": true,
      "box_coupled_re_pass": false,
      "box_coupled_mod_pass": false,
      "box_mod_Z_margin": 0.13339727645507082,
      "box_re_MZ_margin_norm": 0.16040675289696082,
      "box_coupled_mod_margin": -2.2951721375651872
    },
    {
      "sigma": 0.8,
      "t": 25.010858,
      "delta": 0.01,
      "N": 50,
      "H": 25,
      "X_coupled": 100,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": true,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": true,
      "box_re_MmidZ_pass": true,
      "box_coupled_re_pass": false,
      "box_coupled_mod_pass": false,
      "box_mod_Z_margin": 0.243773351656273,
      "box_re_MZ_margin_norm": 0.31096246908418834,
      "box_coupled_mod_margin": -1.7082749592893116
    },
    {
      "sigma": 1.1,
      "t": 14.134725,
      "delta": 0.05,
      "N": 20,
      "H": 12,
      "X_coupled": 40,
      "point_re_Z_pass": true,
      "point_mod_Z_pass": true,
      "point_re_MZ_pass": true,
      "box_re_Z_pass": true,
      "box_mod_Z_pass": false,
      "box_re_MZ_pass": true,
      "box_re_MmidZ_pass": true,
      "box_coupled_re_pass": true,
      "box_coupled_mod_pass": true,
      "box_mod_Z_margin": 0.330819220864214,
      "box_re_MZ_margin_norm": 0.3798304285155609,
      "box_coupled_mod_margin": 0.5001612050130473
    }
  ],
  "coupled_moebius_trapezoid": [
    {
      "H": 20,
      "X": 200,
      "sigma": 0.5,
      "t": 14.134725,
      "actual_rem_abs": 0.014879943957850117,
      "naive_rem_bound": 0.7602730794625717,
      "rem_cancellation_ratio": 0.019571841171028413,
      "pair_cancel_count": 4,
      "pair_cancel_max_residual": 3.076722755842078e-50,
      "kernel_abs_max_sample": 3.683047602552239,
      "kernel_unsigned_bound": 15.375,
      "kernel_ratio_sample": 0.2395478115481131
    },
    {
      "H": 40,
      "X": 400,
      "sigma": 0.6,
      "t": 20.0,
      "actual_rem_abs": 0.011783604973501392,
      "naive_rem_bound": 1.1851029588938795,
      "rem_cancellation_ratio": 0.009943106533545125,
      "pair_cancel_count": 5,
      "pair_cancel_max_residual": 1.684447581579408e-50,
      "kernel_abs_max_sample": 14.302140921780577,
      "kernel_unsigned_bound": 65.125,
      "kernel_ratio_sample": 0.2196106091636173
    },
    {
      "H": 50,
      "X": 500,
      "sigma": 0.7,
      "t": 30.0,
      "actual_rem_abs": 0.005300776080117797,
      "naive_rem_bound": 1.3453258718172014,
      "rem_cancellation_ratio": 0.003940142824249536,
      "pair_cancel_count": 5,
      "pair_cancel_max_residual": 1.492430827540651e-50,
      "kernel_abs_max_sample": 11.87135967009587,
      "kernel_unsigned_bound": 92.5,
      "kernel_ratio_sample": 0.1283390234604959
    }
  ],
  "real_analytic_variant_diagnostic": [
    {
      "epsilon": 0.1,
      "ratios": [
        {
          "t": 1.0,
          "ratio": 1.0000045399929762
        },
        {
          "t": 2.0,
          "ratio": 1.0
        },
        {
          "t": 3.0,
          "ratio": 1.0
        }
      ],
      "nonreal_zero_claimed": false
    },
    {
      "epsilon": 1.0,
      "ratios": [
        {
          "t": 1.0,
          "ratio": 1.0000453999297625
        },
        {
          "t": 2.0,
          "ratio": 1.0
        },
        {
          "t": 3.0,
          "ratio": 1.0
        }
      ],
      "nonreal_zero_claimed": false
    },
    {
      "epsilon": 10.0,
      "ratios": [
        {
          "t": 1.0,
          "ratio": 1.000453999297625
        },
        {
          "t": 2.0,
          "ratio": 1.0
        },
        {
          "t": 3.0,
          "ratio": 1.0
        }
      ],
      "nonreal_zero_claimed": false
    }
  ],
  "terminology_note": "The classical Prime Number Theorem (PNT) is already proved. Open obligations remain: T_*(X) >= -C_eps X^(-1/2+eps), A11-DIRECT/elemT, and the Riemann Hypothesis itself."
};
