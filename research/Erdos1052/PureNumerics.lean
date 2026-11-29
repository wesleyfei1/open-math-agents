import PureTree
import PureDivisors

/-! Kernel-checked numeric leaves and splits of the pure-prefix search. -/

namespace Erdos1052Pure

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option linter.style.longLine false

private theorem node_1 : Checked certificateDivisor 3 [] 1 :=
  .deficit (by decide +kernel)

private theorem node_4 : Checked certificateDivisor 7 [3] (4/3) :=
  .deficit (by decide +kernel)

private theorem node_7 : Checked certificateDivisor 13 [3, 7] (32/21) :=
  .deficit (by decide +kernel)

private theorem node_9 : Checked certificateDivisor 23 [3, 13] (64/39) :=
  .deficit (by decide +kernel)

private theorem node_10 : Checked certificateDivisor 23 [13, 23] (512/299) :=
  .deficit (by decide +kernel)

private theorem node_8 : Checked certificateDivisor 13 [3, 13] (64/39) :=
  .split 23 [13, 23] (512/299)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_9 node_10

private theorem node_6 : Checked certificateDivisor 11 [3, 7] (32/21) :=
  .split 13 [3, 13] (64/39)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_7 node_8

private theorem node_12 : Checked certificateDivisor 13 [7, 11] (128/77) :=
  .deficit (by decide +kernel)

private theorem node_14 : Checked certificateDivisor 31 [11, 13] (256/143) :=
  .deficit (by decide +kernel)

private theorem node_16 : Checked certificateDivisor 43 [11, 13, 31] (8192/4433) :=
  .deficit (by decide +kernel)

private theorem node_18 : Checked certificateDivisor 61 [13, 31, 43] (32768/17329) :=
  .deficit (by decide +kernel)

private theorem node_20 : Checked certificateDivisor 103 [13, 43, 61] (65536/34099) :=
  .deficit (by decide +kernel)

private theorem node_21 : Checked certificateDivisor 103 [43, 61, 103] (524288/270169) :=
  .deficit (by decide +kernel)

private theorem node_19 : Checked certificateDivisor 61 [13, 43, 61] (65536/34099) :=
  .split 103 [43, 61, 103] (524288/270169)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_20 node_21

private theorem node_17 : Checked certificateDivisor 43 [13, 31, 43] (32768/17329) :=
  .split 61 [13, 43, 61] (65536/34099)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_18 node_19

private theorem node_15 : Checked certificateDivisor 31 [11, 13, 31] (8192/4433) :=
  .split 43 [13, 31, 43] (32768/17329)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_16 node_17

private theorem node_13 : Checked certificateDivisor 13 [11, 13] (256/143) :=
  .split 31 [11, 13, 31] (8192/4433)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_14 node_15

private theorem node_11 : Checked certificateDivisor 11 [7, 11] (128/77) :=
  .split 13 [11, 13] (256/143)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_12 node_13

private theorem node_5 : Checked certificateDivisor 7 [3, 7] (32/21) :=
  .split 11 [7, 11] (128/77)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_6 node_11

private theorem node_3 : Checked certificateDivisor 5 [3] (4/3) :=
  .split 7 [3, 7] (32/21)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_4 node_5

private theorem node_23 : Checked certificateDivisor 7 [5] (8/5) :=
  .deficit (by decide +kernel)

private theorem node_27 : Checked certificateDivisor 31 [5, 7] (64/35) :=
  .deficit (by decide +kernel)

private theorem node_29 : Checked certificateDivisor 61 [5, 7, 31] (2048/1085) :=
  .deficit (by decide +kernel)

private theorem node_31 : Checked certificateDivisor 79 [5, 7, 61] (4096/2135) :=
  .deficit (by decide +kernel)

private theorem node_33 : Checked certificateDivisor 127 [7, 61, 79] (65536/33733) :=
  .deficit (by decide +kernel)

private theorem node_35 : Checked certificateDivisor 157 [7, 61, 79, 127] (8388608/4284091) :=
  .deficit (by decide +kernel)

private theorem node_37 : Checked certificateDivisor 223 [7, 61, 127, 157] (16777216/8513953) :=
  .deficit (by decide +kernel)

private theorem node_39 : Checked certificateDivisor 313 [61, 127, 157, 223] (536870912/271230217) :=
  .deficit (by decide +kernel)

private theorem node_40 : Checked certificateDivisor 313 [61, 127, 223, 313] (1073741824/540732853) :=
  .deficit (by decide +kernel)

private theorem node_38 : Checked certificateDivisor 223 [61, 127, 157, 223] (536870912/271230217) :=
  .split 313 [61, 127, 223, 313] (1073741824/540732853)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_39 node_40

private theorem node_36 : Checked certificateDivisor 157 [7, 61, 127, 157] (16777216/8513953) :=
  .split 223 [61, 127, 157, 223] (536870912/271230217)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_37 node_38

private theorem node_34 : Checked certificateDivisor 127 [7, 61, 79, 127] (8388608/4284091) :=
  .split 157 [7, 61, 127, 157] (16777216/8513953)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_35 node_36

private theorem node_32 : Checked certificateDivisor 79 [7, 61, 79] (65536/33733) :=
  .split 127 [7, 61, 79, 127] (8388608/4284091)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_33 node_34

private theorem node_30 : Checked certificateDivisor 61 [5, 7, 61] (4096/2135) :=
  .split 79 [7, 61, 79] (65536/33733)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_31 node_32

private theorem node_28 : Checked certificateDivisor 31 [5, 7, 31] (2048/1085) :=
  .split 61 [5, 7, 61] (4096/2135)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_29 node_30

private theorem node_26 : Checked certificateDivisor 19 [5, 7] (64/35) :=
  .split 31 [5, 7, 31] (2048/1085)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_27 node_28

private theorem node_44 : Checked certificateDivisor 127 [7, 19] (256/133) :=
  .deficit (by decide +kernel)

private theorem node_45 : Checked certificateDivisor 127 [7, 19, 127] (32768/16891) :=
  .deficit (by decide +kernel)

private theorem node_43 : Checked certificateDivisor 37 [7, 19] (256/133) :=
  .split 127 [7, 19, 127] (32768/16891)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_44 node_45

private theorem node_48 : Checked certificateDivisor 127 [7, 37] (512/259) :=
  .deficit (by decide +kernel)

private theorem node_50 : Checked certificateDivisor 223 [7, 37, 127] (65536/32893) :=
  .deficit (by decide +kernel)

private theorem node_51 : Checked certificateDivisor 223 [37, 127, 223] (2097152/1047877) :=
  .overshoot (by norm_num)

private theorem node_49 : Checked certificateDivisor 127 [7, 37, 127] (65536/32893) :=
  .split 223 [37, 127, 223] (2097152/1047877)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_50 node_51

private theorem node_47 : Checked certificateDivisor 73 [7, 37] (512/259) :=
  .split 127 [7, 37, 127] (65536/32893)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_48 node_49

private theorem node_52 : Checked certificateDivisor 73 [7, 73] (1024/511) :=
  .overshoot (by norm_num)

private theorem node_46 : Checked certificateDivisor 37 [7, 37] (512/259) :=
  .split 73 [7, 73] (1024/511)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_47 node_52

private theorem node_42 : Checked certificateDivisor 31 [7, 19] (256/133) :=
  .split 37 [7, 37] (512/259)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_43 node_46

private theorem node_59 : Checked certificateDivisor 433 [7, 19, 31] (8192/4123) :=
  .deficit (by decide +kernel)

private theorem node_60 : Checked certificateDivisor 433 [19, 433] (16384/8227) :=
  .deficit (by decide +kernel)

private theorem node_58 : Checked certificateDivisor 223 [7, 19, 31] (8192/4123) :=
  .split 433 [19, 433] (16384/8227)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_59 node_60

private theorem node_63 : Checked certificateDivisor 991 [19, 31, 223] (262144/131347) :=
  .deficit (by decide +kernel)

private theorem node_65 : Checked certificateDivisor 1783 [19, 223, 991] (8388608/4198867) :=
  .deficit (by decide +kernel)

private theorem node_67 : Checked certificateDivisor 7927 [19, 991, 1783] (67108864/33572107) :=
  .deficit (by decide +kernel)

private theorem node_68 : Checked certificateDivisor 7927 [19, 1783, 7927] (536870912/268542979) :=
  .deficit (by decide +kernel)

private theorem node_66 : Checked certificateDivisor 1783 [19, 991, 1783] (67108864/33572107) :=
  .split 7927 [19, 1783, 7927] (536870912/268542979)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_67 node_68

private theorem node_64 : Checked certificateDivisor 991 [19, 223, 991] (8388608/4198867) :=
  .split 1783 [19, 991, 1783] (67108864/33572107)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_65 node_66

private theorem node_62 : Checked certificateDivisor 607 [19, 31, 223] (262144/131347) :=
  .split 991 [19, 223, 991] (8388608/4198867)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_63 node_64

private theorem node_73 : Checked certificateDivisor 3967 [31, 223, 607] (8388608/4196191) :=
  .deficit (by decide +kernel)

private theorem node_76 : Checked certificateDivisor 8191 [223, 607, 3967] (1073741824/536977087) :=
  .deficit (by decide +kernel)

private theorem node_79 : Checked certificateDivisor 19423 [223, 607, 3967, 8191] (8796093022208/4398379319617) :=
  .deficit (by decide +kernel)

private theorem node_83 : Checked certificateDivisor 155383 [223, 3967, 8191, 19423] (281474976710656/140740892133313) :=
  .deficit (by decide +kernel)

private theorem node_84 : Checked certificateDivisor 155383 [223, 3967, 8191, 155383] (2251799813685248/1125919890972073) :=
  .deficit (by decide +kernel)

private theorem node_82 : Checked certificateDivisor 131071 [223, 3967, 8191, 19423] (281474976710656/140740892133313) :=
  .split 155383 [223, 3967, 8191, 155383] (2251799813685248/1125919890972073)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_83 node_84

private theorem node_86 : Checked certificateDivisor 155383 [223, 3967, 8191, 19423, 131071] (36893488147419103232/18447049472805468223) :=
  .deficit (by decide +kernel)

private theorem node_88 : Checked certificateDivisor 262111 [223, 3967, 8191, 131071, 155383] (295147905179352825856/147575446029600580183) :=
  .deficit (by decide +kernel)

private theorem node_90 : Checked certificateDivisor 524221 [223, 3967, 131071, 155383, 262111] (9444732965739290427392/4722396256167090425143) :=
  .deficit (by decide +kernel)

private theorem node_92 : Checked certificateDivisor 524287 [223, 3967, 131071, 155383, 524221] (18889465931478580854784/9444774495554052709573) :=
  .deficit (by decide +kernel)

private theorem node_94 : Checked certificateDivisor 1048573 [223, 3967, 131071, 155383, 524221, 524287] (9903520314283042199192993792/4951772485950547632943899451) :=
  .deficit (by decide +kernel)

private theorem node_97 : Checked certificateDivisor 2031103 [223, 3967, 131071, 155383, 524221, 1048573] (19807040628566084398385987584/9903535527126599711835089329) :=
  .deficit (by decide +kernel)

private theorem node_98 : Checked certificateDivisor 2031103 [223, 131071, 155383, 524221, 1048573, 2031103] (10141204801825835211973625643008/5070607693408978586969343443761) :=
  .deficit (by decide +kernel)

private theorem node_96 : Checked certificateDivisor 1769281 [223, 3967, 131071, 155383, 524221, 1048573] (19807040628566084398385987584/9903535527126599711835089329) :=
  .split 2031103 [223, 131071, 155383, 524221, 1048573, 2031103] (10141204801825835211973625643008/5070607693408978586969343443761)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_97 node_98

private theorem node_99 : Checked certificateDivisor 1769281 [131071, 155383, 524221, 1048573, 1769281] (39614081257132168796771975168/19807059859276336349722993489) :=
  .deficit (by decide +kernel)

private theorem node_95 : Checked certificateDivisor 1048573 [223, 3967, 131071, 155383, 524221, 1048573] (19807040628566084398385987584/9903535527126599711835089329) :=
  .split 1769281 [131071, 155383, 524221, 1048573, 1769281] (39614081257132168796771975168/19807059859276336349722993489)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_96 node_99

private theorem node_93 : Checked certificateDivisor 524287 [223, 3967, 131071, 155383, 524221, 524287] (9903520314283042199192993792/4951772485950547632943899451) :=
  .split 1048573 [223, 3967, 131071, 155383, 524221, 1048573] (19807040628566084398385987584/9903535527126599711835089329)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_94 node_95

private theorem node_91 : Checked certificateDivisor 524221 [223, 3967, 131071, 155383, 524221] (18889465931478580854784/9444774495554052709573) :=
  .split 524287 [223, 3967, 131071, 155383, 524221, 524287] (9903520314283042199192993792/4951772485950547632943899451)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_92 node_93

private theorem node_89 : Checked certificateDivisor 262111 [223, 3967, 131071, 155383, 262111] (9444732965739290427392/4722396256167090425143) :=
  .split 524221 [223, 3967, 131071, 155383, 524221] (18889465931478580854784/9444774495554052709573)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_90 node_91

private theorem node_87 : Checked certificateDivisor 155383 [223, 3967, 8191, 131071, 155383] (295147905179352825856/147575446029600580183) :=
  .split 262111 [223, 3967, 131071, 155383, 262111] (9444732965739290427392/4722396256167090425143)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_88 node_89

private theorem node_85 : Checked certificateDivisor 131071 [223, 3967, 8191, 19423, 131071] (36893488147419103232/18447049472805468223) :=
  .split 155383 [223, 3967, 8191, 131071, 155383] (295147905179352825856/147575446029600580183)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_86 node_87

private theorem node_81 : Checked certificateDivisor 126943 [223, 3967, 8191, 19423] (281474976710656/140740892133313) :=
  .split 131071 [223, 3967, 8191, 19423, 131071] (36893488147419103232/18447049472805468223)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_82 node_85

private theorem node_102 : Checked certificateDivisor 155383 [223, 8191, 19423, 126943] (9007199254740992/4503673070350177) :=
  .deficit (by decide +kernel)

private theorem node_104 : Checked certificateDivisor 262111 [223, 8191, 126943, 155383] (72057594037927936/36029152689606217) :=
  .deficit (by decide +kernel)

private theorem node_106 : Checked certificateDivisor 524221 [223, 126943, 155383, 262111] (2305843009213693952/1152928487440529257) :=
  .deficit (by decide +kernel)

private theorem node_107 : Checked certificateDivisor 524221 [223, 126943, 155383, 524221] (4611686018427387904/2305852576254188827) :=
  .deficit (by decide +kernel)

private theorem node_105 : Checked certificateDivisor 262111 [223, 126943, 155383, 262111] (2305843009213693952/1152928487440529257) :=
  .split 524221 [223, 126943, 155383, 524221] (4611686018427387904/2305852576254188827)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_106 node_107

private theorem node_103 : Checked certificateDivisor 155383 [223, 8191, 126943, 155383] (72057594037927936/36029152689606217) :=
  .split 262111 [223, 126943, 155383, 262111] (2305843009213693952/1152928487440529257)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_104 node_105

private theorem node_101 : Checked certificateDivisor 131071 [223, 8191, 19423, 126943] (9007199254740992/4503673070350177) :=
  .split 155383 [223, 8191, 126943, 155383] (72057594037927936/36029152689606217)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_102 node_103

private theorem node_110 : Checked certificateDivisor 262111 [223, 8191, 19423, 126943, 131071] (1180591620717411303424/590300933003868049567) :=
  .deficit (by decide +kernel)

private theorem node_112 : Checked certificateDivisor 524221 [223, 19423, 126943, 131071, 262111] (37778931862957161709568/18889557789107173524607) :=
  .deficit (by decide +kernel)

private theorem node_114 : Checked certificateDivisor 524287 [223, 19423, 126943, 131071, 524221] (75557863725914323419136/37779043511197742987677) :=
  .deficit (by decide +kernel)

private theorem node_116 : Checked certificateDivisor 1048573 [223, 19423, 126943, 131071, 524221, 524287] (39614081257132168796771975168/19807061385355331077780211299) :=
  .deficit (by decide +kernel)

private theorem node_120 : Checked certificateDivisor 16248703 [223, 19423, 126943, 131071, 524221, 1048573] (79228162514264337593543950336/39614084991667150957817434921) :=
  .deficit (by decide +kernel)

private theorem node_122 : Checked certificateDivisor 67108351 [223, 19423, 131071, 524221, 1048573, 16248703] (10141204801825835211973625643008/5070602566871406936733345109641) :=
  .deficit (by decide +kernel)

private theorem node_124 : Checked certificateDivisor 116916223 [223, 19423, 524221, 1048573, 16248703, 67108351] (5192296858534827628530496329220096/2596148475552237707609891715344521) :=
  .deficit (by decide +kernel)

private theorem node_126 : Checked certificateDivisor 536866807 [19423, 524221, 1048573, 16248703, 67108351, 116916223] (2722258935367507707706996859454145691648/1361129480308410188214918819717814076521) :=
  .deficit (by decide +kernel)

private theorem node_127 : Checked certificateDivisor 536866807 [19423, 524221, 1048573, 16248703, 116916223, 536866807] (21778071482940061661655974875633165533184/10889035822184716668022620560384675288497) :=
  .deficit (by decide +kernel)

private theorem node_125 : Checked certificateDivisor 116916223 [19423, 524221, 1048573, 16248703, 67108351, 116916223] (2722258935367507707706996859454145691648/1361129480308410188214918819717814076521) :=
  .split 536866807 [19423, 524221, 1048573, 16248703, 116916223, 536866807] (21778071482940061661655974875633165533184/10889035822184716668022620560384675288497)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_126 node_127

private theorem node_123 : Checked certificateDivisor 67108351 [223, 19423, 524221, 1048573, 16248703, 67108351] (5192296858534827628530496329220096/2596148475552237707609891715344521) :=
  .split 116916223 [19423, 524221, 1048573, 16248703, 67108351, 116916223] (2722258935367507707706996859454145691648/1361129480308410188214918819717814076521)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_124 node_125

private theorem node_121 : Checked certificateDivisor 16248703 [223, 19423, 131071, 524221, 1048573, 16248703] (10141204801825835211973625643008/5070602566871406936733345109641) :=
  .split 67108351 [223, 19423, 524221, 1048573, 16248703, 67108351] (5192296858534827628530496329220096/2596148475552237707609891715344521)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_122 node_123

private theorem node_119 : Checked certificateDivisor 8662657 [223, 19423, 126943, 131071, 524221, 1048573] (79228162514264337593543950336/39614084991667150957817434921) :=
  .split 16248703 [223, 19423, 131071, 524221, 1048573, 16248703] (10141204801825835211973625643008/5070602566871406936733345109641)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_120 node_121

private theorem node_128 : Checked certificateDivisor 8662657 [126943, 131071, 524221, 1048573, 8662657] (158456325028528675187087900672/79228160837392030694226623593) :=
  .overshoot (by norm_num)

private theorem node_118 : Checked certificateDivisor 4194271 [223, 19423, 126943, 131071, 524221, 1048573] (79228162514264337593543950336/39614084991667150957817434921) :=
  .split 8662657 [126943, 131071, 524221, 1048573, 8662657] (158456325028528675187087900672/79228160837392030694226623593)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_119 node_128

private theorem node_129 : Checked certificateDivisor 4194271 [223, 19423, 126943, 524221, 1048573, 4194271] (2535301200456458802993406410752/1267650417499559573933180418121) :=
  .overshoot (by norm_num)

private theorem node_117 : Checked certificateDivisor 1048573 [223, 19423, 126943, 131071, 524221, 1048573] (79228162514264337593543950336/39614084991667150957817434921) :=
  .split 4194271 [223, 19423, 126943, 524221, 1048573, 4194271] (2535301200456458802993406410752/1267650417499559573933180418121)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_118 node_129

private theorem node_115 : Checked certificateDivisor 524287 [223, 19423, 126943, 131071, 524221, 524287] (39614081257132168796771975168/19807061385355331077780211299) :=
  .split 1048573 [223, 19423, 126943, 131071, 524221, 1048573] (79228162514264337593543950336/39614084991667150957817434921)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_116 node_117

private theorem node_113 : Checked certificateDivisor 524221 [223, 19423, 126943, 131071, 524221] (75557863725914323419136/37779043511197742987677) :=
  .split 524287 [223, 19423, 126943, 131071, 524221, 524287] (39614081257132168796771975168/19807061385355331077780211299)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_114 node_115

private theorem node_111 : Checked certificateDivisor 262111 [223, 19423, 126943, 131071, 262111] (37778931862957161709568/18889557789107173524607) :=
  .split 524221 [223, 19423, 126943, 131071, 524221] (75557863725914323419136/37779043511197742987677)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_112 node_113

private theorem node_109 : Checked certificateDivisor 155383 [223, 8191, 19423, 126943, 131071] (1180591620717411303424/590300933003868049567) :=
  .split 262111 [223, 19423, 126943, 131071, 262111] (37778931862957161709568/18889557789107173524607)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_110 node_111

private theorem node_133 : Checked certificateDivisor 1048447 [223, 8191, 126943, 131071, 155383] (9444732965739290427392/4722377072179376468407) :=
  .deficit (by decide +kernel)

private theorem node_135 : Checked certificateDivisor 2096893 [223, 126943, 131071, 155383, 1048447] (1208925819614629174706176/604463688706537751211319) :=
  .deficit (by decide +kernel)

private theorem node_136 : Checked certificateDivisor 2096893 [223, 126943, 131071, 155383, 2096893] (2417851639229258349412352/1208926800880653065677861) :=
  .deficit (by decide +kernel)

private theorem node_134 : Checked certificateDivisor 1048447 [223, 126943, 131071, 155383, 1048447] (1208925819614629174706176/604463688706537751211319) :=
  .split 2096893 [223, 126943, 131071, 155383, 2096893] (2417851639229258349412352/1208926800880653065677861)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_135 node_136

private theorem node_132 : Checked certificateDivisor 524287 [223, 8191, 126943, 131071, 155383] (9444732965739290427392/4722377072179376468407) :=
  .split 1048447 [223, 126943, 131071, 155383, 1048447] (1208925819614629174706176/604463688706537751211319)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_133 node_134

private theorem node_140 : Checked certificateDivisor 4194271 [223, 8191, 126943, 131071, 155383, 524287] (4951760157141521099596496896/2475880908041708750491700809) :=
  .deficit (by decide +kernel)

private theorem node_143 : Checked certificateDivisor 16777183 [223, 8191, 126943, 155383, 524287, 4194271] (158456325028528675187087900672/79228170167718303840159733609) :=
  .deficit (by decide +kernel)

private theorem node_145 : Checked certificateDivisor 33554167 [223, 8191, 126943, 155383, 4194271, 16777183] (5070602400912917605986812821504/2535301294250955442297754092681) :=
  .deficit (by decide +kernel)

private theorem node_149 : Checked certificateDivisor 259979263 [223, 8191, 126943, 155383, 16777183, 33554167] (40564819207303340847894502572032/20282409749539955529916332194737) :=
  .deficit (by decide +kernel)

private theorem node_151 : Checked certificateDivisor 1073733343 [223, 8191, 155383, 16777183, 33554167, 259979263] (83076749736557242056487941267521536/41538375007282104784985564352905617) :=
  .deficit (by decide +kernel)

private theorem node_153 : Checked certificateDivisor 1108813087 [223, 8191, 155383, 16777183, 259979263, 1073733343] (2658455991569831745807614120560689152/1329227998995077532839925551404300393) :=
  .deficit (by decide +kernel)

private theorem node_154 : Checked certificateDivisor 1108813087 [8191, 16777183, 259979263, 1073733343, 1108813087] (85070591730234615865843651857942052864/42535295929481375443290776957431570399) :=
  .deficit (by decide +kernel)

private theorem node_152 : Checked certificateDivisor 1073733343 [223, 8191, 155383, 16777183, 259979263, 1073733343] (2658455991569831745807614120560689152/1329227998995077532839925551404300393) :=
  .split 1108813087 [8191, 16777183, 259979263, 1073733343, 1108813087] (85070591730234615865843651857942052864/42535295929481375443290776957431570399)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_153 node_154

private theorem node_150 : Checked certificateDivisor 259979263 [223, 8191, 155383, 16777183, 33554167, 259979263] (83076749736557242056487941267521536/41538375007282104784985564352905617) :=
  .split 1073733343 [223, 8191, 155383, 16777183, 259979263, 1073733343] (2658455991569831745807614120560689152/1329227998995077532839925551404300393)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_151 node_152

private theorem node_148 : Checked certificateDivisor 233803903 [223, 8191, 126943, 155383, 16777183, 33554167] (40564819207303340847894502572032/20282409749539955529916332194737) :=
  .split 259979263 [223, 8191, 155383, 16777183, 33554167, 259979263] (83076749736557242056487941267521536/41538375007282104784985564352905617)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_149 node_150

private theorem node_157 : Checked certificateDivisor 1073733343 [126943, 155383, 16777183, 33554167, 233803903] (5192296858534827628530496329220096/2596148436837157515298083224108527) :=
  .deficit (by decide +kernel)

private theorem node_158 : Checked certificateDivisor 1073733343 [126943, 155383, 16777183, 233803903, 1073733343] (166153499473114484112975882535043072/83076749901417176755381367140309783) :=
  .deficit (by decide +kernel)

private theorem node_156 : Checked certificateDivisor 259979263 [126943, 155383, 16777183, 33554167, 233803903] (5192296858534827628530496329220096/2596148436837157515298083224108527) :=
  .split 1073733343 [126943, 155383, 16777183, 233803903, 1073733343] (166153499473114484112975882535043072/83076749901417176755381367140309783)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_157 node_158

private theorem node_159 : Checked certificateDivisor 259979263 [155383, 16777183, 33554167, 233803903, 259979263] (10633823966279326983230456482242756608/5316911978191205988846229425146709007) :=
  .overshoot (by norm_num)

private theorem node_155 : Checked certificateDivisor 233803903 [126943, 155383, 16777183, 33554167, 233803903] (5192296858534827628530496329220096/2596148436837157515298083224108527) :=
  .split 259979263 [155383, 16777183, 33554167, 233803903, 259979263] (10633823966279326983230456482242756608/5316911978191205988846229425146709007)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_156 node_159

private theorem node_147 : Checked certificateDivisor 116916223 [223, 8191, 126943, 155383, 16777183, 33554167] (40564819207303340847894502572032/20282409749539955529916332194737) :=
  .split 233803903 [126943, 155383, 16777183, 33554167, 233803903] (5192296858534827628530496329220096/2596148436837157515298083224108527)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_148 node_155

private theorem node_160 : Checked certificateDivisor 116916223 [8191, 126943, 155383, 16777183, 33554167, 116916223] (21267647932558653966460912964485513216/10633823951814294117245655005479598737) :=
  .overshoot (by norm_num)

private theorem node_146 : Checked certificateDivisor 33554167 [223, 8191, 126943, 155383, 16777183, 33554167] (40564819207303340847894502572032/20282409749539955529916332194737) :=
  .split 116916223 [8191, 126943, 155383, 16777183, 33554167, 116916223] (21267647932558653966460912964485513216/10633823951814294117245655005479598737)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_147 node_160

private theorem node_144 : Checked certificateDivisor 16777183 [223, 8191, 126943, 155383, 4194271, 16777183] (5070602400912917605986812821504/2535301294250955442297754092681) :=
  .split 33554167 [223, 8191, 126943, 155383, 16777183, 33554167] (40564819207303340847894502572032/20282409749539955529916332194737)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_145 node_146

private theorem node_142 : Checked certificateDivisor 16248703 [223, 8191, 126943, 155383, 524287, 4194271] (158456325028528675187087900672/79228170167718303840159733609) :=
  .split 16777183 [223, 8191, 126943, 155383, 4194271, 16777183] (5070602400912917605986812821504/2535301294250955442297754092681)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_143 node_144

private theorem node_163 : Checked certificateDivisor 33554167 [223, 8191, 155383, 524287, 4194271, 16248703] (20282409603651670423947251286016/10141205157343964667311430988489) :=
  .deficit (by decide +kernel)

private theorem node_167 : Checked certificateDivisor 1073733343 [223, 8191, 155383, 524287, 16248703, 33554167] (162259276829213363391578010288128/81129638840880969991940720186353) :=
  .deficit (by decide +kernel)

private theorem node_168 : Checked certificateDivisor 1073733343 [223, 8191, 155383, 524287, 16248703, 1073733343] (5192296858534827628530496329220096/2596148440490320292395552318241737) :=
  .deficit (by decide +kernel)

private theorem node_166 : Checked certificateDivisor 233803903 [223, 8191, 155383, 524287, 16248703, 33554167] (162259276829213363391578010288128/81129638840880969991940720186353) :=
  .split 1073733343 [223, 8191, 155383, 524287, 16248703, 1073733343] (5192296858534827628530496329220096/2596148440490320292395552318241737)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_167 node_168

private theorem node_172 : Checked certificateDivisor 2147483647 [155383, 524287, 16248703, 33554167, 233803903] (20769187434139310514121985316880384/10384593727216937074948616864402863) :=
  .deficit (by decide +kernel)

private theorem node_173 : Checked certificateDivisor 2147483647 [155383, 524287, 16248703, 33554167, 233803903, 2147483647] (44601490397061246283071436545296723011960832/22300745209937151189880168081573564712481361) :=
  .deficit (by decide +kernel)

private theorem node_171 : Checked certificateDivisor 2079833983 [155383, 524287, 16248703, 33554167, 233803903] (20769187434139310514121985316880384/10384593727216937074948616864402863) :=
  .split 2147483647 [155383, 524287, 16248703, 33554167, 233803903, 2147483647] (44601490397061246283071436545296723011960832/22300745209937151189880168081573564712481361)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_172 node_173

private theorem node_175 : Checked certificateDivisor 2147483647 [155383, 524287, 33554167, 233803903, 2079833983] (2658455991569831745807614120560689152/1329227996444665013672214412032269743) :=
  .deficit (by decide +kernel)

private theorem node_177 : Checked certificateDivisor 5091590143 [155383, 524287, 33554167, 233803903, 2079833983, 2147483647] (5708990770823839524233143877797980545530986496/2854495385499492257254111868117019309385392721) :=
  .deficit (by decide +kernel)

private theorem node_178 : Checked certificateDivisor 5091590143 [524287, 33554167, 233803903, 2079833983, 2147483647, 5091590143] (187072209578355573530071658587684226515959365500928/93536104773676656445942324668232248612829800984841) :=
  .overshoot (by norm_num)

private theorem node_176 : Checked certificateDivisor 2147483647 [155383, 524287, 33554167, 233803903, 2079833983, 2147483647] (5708990770823839524233143877797980545530986496/2854495385499492257254111868117019309385392721) :=
  .split 5091590143 [524287, 33554167, 233803903, 2079833983, 2147483647, 5091590143] (187072209578355573530071658587684226515959365500928/93536104773676656445942324668232248612829800984841)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_177 node_178

private theorem node_174 : Checked certificateDivisor 2079833983 [155383, 524287, 33554167, 233803903, 2079833983] (2658455991569831745807614120560689152/1329227996444665013672214412032269743) :=
  .split 2147483647 [155383, 524287, 33554167, 233803903, 2079833983, 2147483647] (5708990770823839524233143877797980545530986496/2854495385499492257254111868117019309385392721)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_175 node_176

private theorem node_170 : Checked certificateDivisor 1073733343 [155383, 524287, 16248703, 33554167, 233803903] (20769187434139310514121985316880384/10384593727216937074948616864402863) :=
  .split 2079833983 [155383, 524287, 33554167, 233803903, 2079833983] (2658455991569831745807614120560689152/1329227996444665013672214412032269743)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_171 node_174

private theorem node_182 : Checked certificateDivisor 5091590143 [155383, 524287, 16248703, 233803903, 1073733343] (664613997892457936451903530140172288/332306998961454532061702498501645527) :=
  .deficit (by decide +kernel)

private theorem node_183 : Checked certificateDivisor 5091590143 [524287, 16248703, 233803903, 1073733343, 5091590143] (21778071482940061661655974875633165533184/10889035739830310474041831533497555295967) :=
  .overshoot (by norm_num)

private theorem node_181 : Checked certificateDivisor 2147483647 [155383, 524287, 16248703, 233803903, 1073733343] (664613997892457936451903530140172288/332306998961454532061702498501645527) :=
  .split 5091590143 [524287, 16248703, 233803903, 1073733343, 5091590143] (21778071482940061661655974875633165533184/10889035739830310474041831533497555295967)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_182 node_183

private theorem node_184 : Checked certificateDivisor 2147483647 [155383, 524287, 16248703, 233803903, 1073733343, 2147483647] (1427247692705959881058285969449495136382746624/713623846053369590936543310511325771823196969) :=
  .overshoot (by norm_num)

private theorem node_180 : Checked certificateDivisor 2079833983 [155383, 524287, 16248703, 233803903, 1073733343] (664613997892457936451903530140172288/332306998961454532061702498501645527) :=
  .split 2147483647 [155383, 524287, 16248703, 233803903, 1073733343, 2147483647] (1427247692705959881058285969449495136382746624/713623846053369590936543310511325771823196969)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_181 node_184

private theorem node_185 : Checked certificateDivisor 2079833983 [155383, 524287, 233803903, 1073733343, 2079833983] (85070591730234615865843651857942052864/42535295846614886301466148357793785047) :=
  .overshoot (by norm_num)

private theorem node_179 : Checked certificateDivisor 1073733343 [155383, 524287, 16248703, 233803903, 1073733343] (664613997892457936451903530140172288/332306998961454532061702498501645527) :=
  .split 2079833983 [155383, 524287, 233803903, 1073733343, 2079833983] (85070591730234615865843651857942052864/42535295846614886301466148357793785047)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_180 node_185

private theorem node_169 : Checked certificateDivisor 233803903 [155383, 524287, 16248703, 33554167, 233803903] (20769187434139310514121985316880384/10384593727216937074948616864402863) :=
  .split 1073733343 [155383, 524287, 16248703, 233803903, 1073733343] (664613997892457936451903530140172288/332306998961454532061702498501645527)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_170 node_179

private theorem node_165 : Checked certificateDivisor 116916223 [223, 8191, 155383, 524287, 16248703, 33554167] (162259276829213363391578010288128/81129638840880969991940720186353) :=
  .split 233803903 [155383, 524287, 16248703, 33554167, 233803903] (20769187434139310514121985316880384/10384593727216937074948616864402863)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_166 node_169

private theorem node_186 : Checked certificateDivisor 116916223 [8191, 155383, 524287, 16248703, 33554167, 116916223] (85070591730234615865843651857942052864/42535295724797762349928472843445062353) :=
  .overshoot (by norm_num)

private theorem node_164 : Checked certificateDivisor 33554167 [223, 8191, 155383, 524287, 16248703, 33554167] (162259276829213363391578010288128/81129638840880969991940720186353) :=
  .split 116916223 [8191, 155383, 524287, 16248703, 33554167, 116916223] (85070591730234615865843651857942052864/42535295724797762349928472843445062353)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_165 node_186

private theorem node_162 : Checked certificateDivisor 16777183 [223, 8191, 155383, 524287, 4194271, 16248703] (20282409603651670423947251286016/10141205157343964667311430988489) :=
  .split 33554167 [223, 8191, 155383, 524287, 16248703, 33554167] (162259276829213363391578010288128/81129638840880969991940720186353)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_163 node_164

private theorem node_187 : Checked certificateDivisor 16777183 [223, 8191, 155383, 4194271, 16248703, 16777183] (649037107316853453566312041152512/324518545692156183863071172250601) :=
  .overshoot (by norm_num)

private theorem node_161 : Checked certificateDivisor 16248703 [223, 8191, 155383, 524287, 4194271, 16248703] (20282409603651670423947251286016/10141205157343964667311430988489) :=
  .split 16777183 [223, 8191, 155383, 4194271, 16248703, 16777183] (649037107316853453566312041152512/324518545692156183863071172250601)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_162 node_187

private theorem node_141 : Checked certificateDivisor 4194271 [223, 8191, 126943, 155383, 524287, 4194271] (158456325028528675187087900672/79228170167718303840159733609) :=
  .split 16248703 [223, 8191, 155383, 524287, 4194271, 16248703] (20282409603651670423947251286016/10141205157343964667311430988489)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_142 node_161

private theorem node_139 : Checked certificateDivisor 1048573 [223, 8191, 126943, 131071, 155383, 524287] (4951760157141521099596496896/2475880908041708750491700809) :=
  .split 4194271 [223, 8191, 126943, 155383, 524287, 4194271] (158456325028528675187087900672/79228170167718303840159733609)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_140 node_141

private theorem node_188 : Checked certificateDivisor 1048573 [223, 8191, 126943, 131071, 155383, 1048573] (9903520314283042199192993792/4951757093706345321606933211) :=
  .overshoot (by norm_num)

private theorem node_138 : Checked certificateDivisor 1048447 [223, 8191, 126943, 131071, 155383, 524287] (4951760157141521099596496896/2475880908041708750491700809) :=
  .split 1048573 [223, 8191, 126943, 131071, 155383, 1048573] (9903520314283042199192993792/4951757093706345321606933211)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_139 node_188

private theorem node_189 : Checked certificateDivisor 1048447 [223, 126943, 131071, 155383, 524287, 1048447] (633825300114114700748351602688/316912453960884557969328804553) :=
  .overshoot (by norm_num)

private theorem node_137 : Checked certificateDivisor 524287 [223, 8191, 126943, 131071, 155383, 524287] (4951760157141521099596496896/2475880908041708750491700809) :=
  .split 1048447 [223, 126943, 131071, 155383, 524287, 1048447] (633825300114114700748351602688/316912453960884557969328804553)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_138 node_189

private theorem node_131 : Checked certificateDivisor 262111 [223, 8191, 126943, 131071, 155383] (9444732965739290427392/4722377072179376468407) :=
  .split 524287 [223, 8191, 126943, 131071, 155383, 524287] (4951760157141521099596496896/2475880908041708750491700809)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_132 node_137

private theorem node_190 : Checked certificateDivisor 262111 [223, 126943, 131071, 155383, 262111] (302231454903657293676544/151115489777317610244247) :=
  .overshoot (by norm_num)

private theorem node_130 : Checked certificateDivisor 155383 [223, 8191, 126943, 131071, 155383] (9444732965739290427392/4722377072179376468407) :=
  .split 262111 [223, 126943, 131071, 155383, 262111] (302231454903657293676544/151115489777317610244247)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_131 node_190

private theorem node_108 : Checked certificateDivisor 131071 [223, 8191, 19423, 126943, 131071] (1180591620717411303424/590300933003868049567) :=
  .split 155383 [223, 8191, 126943, 131071, 155383] (9444732965739290427392/4722377072179376468407)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_109 node_130

private theorem node_100 : Checked certificateDivisor 126943 [223, 8191, 19423, 126943] (9007199254740992/4503673070350177) :=
  .split 131071 [223, 8191, 19423, 126943, 131071] (1180591620717411303424/590300933003868049567)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_101 node_108

private theorem node_80 : Checked certificateDivisor 19423 [223, 3967, 8191, 19423] (281474976710656/140740892133313) :=
  .split 126943 [223, 8191, 19423, 126943] (9007199254740992/4503673070350177)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_81 node_100

private theorem node_78 : Checked certificateDivisor 16381 [223, 607, 3967, 8191] (8796093022208/4398379319617) :=
  .split 19423 [223, 3967, 8191, 19423] (281474976710656/140740892133313)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_79 node_80

private theorem node_194 : Checked certificateDivisor 131071 [223, 607, 3967, 16381] (17592186044416/8796221662147) :=
  .deficit (by decide +kernel)

private theorem node_195 : Checked certificateDivisor 131071 [223, 607, 3967, 16381, 131071] (2305843009213693952/1152929569479269437) :=
  .deficit (by decide +kernel)

private theorem node_193 : Checked certificateDivisor 126943 [223, 607, 3967, 16381] (17592186044416/8796221662147) :=
  .split 131071 [223, 607, 3967, 16381, 131071] (2305843009213693952/1152929569479269437)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_194 node_195

private theorem node_197 : Checked certificateDivisor 131071 [223, 607, 16381, 126943] (562949953421312/281476875840163) :=
  .deficit (by decide +kernel)

private theorem node_198 : Checked certificateDivisor 131071 [223, 607, 16381, 126943, 131071] (73786976294838206464/36893455593246004573) :=
  .overshoot (by norm_num)

private theorem node_196 : Checked certificateDivisor 126943 [223, 607, 16381, 126943] (562949953421312/281476875840163) :=
  .split 131071 [223, 607, 16381, 126943, 131071] (73786976294838206464/36893455593246004573)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_197 node_198

private theorem node_192 : Checked certificateDivisor 19423 [223, 607, 3967, 16381] (17592186044416/8796221662147) :=
  .split 126943 [223, 607, 16381, 126943] (562949953421312/281476875840163)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_193 node_196

private theorem node_199 : Checked certificateDivisor 19423 [223, 3967, 16381, 19423] (562949953421312/281464601884483) :=
  .overshoot (by norm_num)

private theorem node_191 : Checked certificateDivisor 16381 [223, 607, 3967, 16381] (17592186044416/8796221662147) :=
  .split 19423 [223, 3967, 16381, 19423] (562949953421312/281464601884483)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_192 node_199

private theorem node_77 : Checked certificateDivisor 8191 [223, 607, 3967, 8191] (8796093022208/4398379319617) :=
  .split 16381 [223, 607, 3967, 16381] (17592186044416/8796221662147)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_78 node_191

private theorem node_75 : Checked certificateDivisor 7933 [223, 607, 3967] (1073741824/536977087) :=
  .split 8191 [223, 607, 3967, 8191] (8796093022208/4398379319617)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_76 node_77

private theorem node_202 : Checked certificateDivisor 19423 [223, 607, 7933] (2147483648/1073818813) :=
  .deficit (by decide +kernel)

private theorem node_205 : Checked certificateDivisor 131071 [223, 7933, 19423] (68719476736/34360432957) :=
  .deficit (by decide +kernel)

private theorem node_207 : Checked certificateDivisor 155383 [223, 7933, 19423, 131071] (9007199254740992/4503656308106947) :=
  .deficit (by decide +kernel)

private theorem node_209 : Checked certificateDivisor 524287 [223, 7933, 131071, 155383] (72057594037927936/36029018592523387) :=
  .deficit (by decide +kernel)

private theorem node_211 : Checked certificateDivisor 1015423 [223, 7933, 131071, 155383, 524287] (37778931862957161709568/18889546070818309000069) :=
  .deficit (by decide +kernel)

private theorem node_212 : Checked certificateDivisor 1015423 [223, 131071, 155383, 524287, 1015423] (4835703278458516698824704/2417859515929476841015639) :=
  .deficit (by decide +kernel)

private theorem node_210 : Checked certificateDivisor 524287 [223, 7933, 131071, 155383, 524287] (37778931862957161709568/18889546070818309000069) :=
  .split 1015423 [223, 131071, 155383, 524287, 1015423] (4835703278458516698824704/2417859515929476841015639)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_211 node_212

private theorem node_208 : Checked certificateDivisor 155383 [223, 7933, 131071, 155383] (72057594037927936/36029018592523387) :=
  .split 524287 [223, 7933, 131071, 155383, 524287] (37778931862957161709568/18889546070818309000069)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_209 node_210

private theorem node_206 : Checked certificateDivisor 131071 [223, 7933, 19423, 131071] (9007199254740992/4503656308106947) :=
  .split 155383 [223, 7933, 131071, 155383] (72057594037927936/36029018592523387)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_207 node_208

private theorem node_204 : Checked certificateDivisor 63463 [223, 7933, 19423] (68719476736/34360432957) :=
  .split 131071 [223, 7933, 19423, 131071] (9007199254740992/4503656308106947)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_205 node_206

private theorem node_215 : Checked certificateDivisor 155383 [223, 19423, 63463] (549755813888/274879132327) :=
  .deficit (by decide +kernel)

private theorem node_216 : Checked certificateDivisor 155383 [223, 63463, 155383] (4398046511104/2199018906367) :=
  .overshoot (by norm_num)

private theorem node_214 : Checked certificateDivisor 131071 [223, 19423, 63463] (549755813888/274879132327) :=
  .split 155383 [223, 63463, 155383] (4398046511104/2199018906367)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_215 node_216

private theorem node_217 : Checked certificateDivisor 131071 [223, 19423, 63463, 131071] (72057594037927936/36028682753232217) :=
  .overshoot (by norm_num)

private theorem node_213 : Checked certificateDivisor 63463 [223, 19423, 63463] (549755813888/274879132327) :=
  .split 131071 [223, 19423, 63463, 131071] (72057594037927936/36028682753232217)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_214 node_217

private theorem node_203 : Checked certificateDivisor 19423 [223, 7933, 19423] (68719476736/34360432957) :=
  .split 63463 [223, 19423, 63463] (549755813888/274879132327)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_204 node_213

private theorem node_201 : Checked certificateDivisor 8191 [223, 607, 7933] (2147483648/1073818813) :=
  .split 19423 [223, 7933, 19423] (68719476736/34360432957)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_202 node_203

private theorem node_218 : Checked certificateDivisor 8191 [223, 607, 7933, 8191] (17592186044416/8795649897283) :=
  .overshoot (by norm_num)

private theorem node_200 : Checked certificateDivisor 7933 [223, 607, 7933] (2147483648/1073818813) :=
  .split 8191 [223, 607, 7933, 8191] (17592186044416/8795649897283)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_201 node_218

private theorem node_74 : Checked certificateDivisor 3967 [223, 607, 3967] (1073741824/536977087) :=
  .split 7933 [223, 607, 7933] (2147483648/1073818813)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_75 node_200

private theorem node_72 : Checked certificateDivisor 1783 [31, 223, 607] (8388608/4196191) :=
  .split 3967 [223, 607, 3967] (1073741824/536977087)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_73 node_74

private theorem node_219 : Checked certificateDivisor 1783 [31, 607, 1783] (67108864/33550711) :=
  .overshoot (by norm_num)

private theorem node_71 : Checked certificateDivisor 1213 [31, 223, 607] (8388608/4196191) :=
  .split 1783 [31, 607, 1783] (67108864/33550711)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_72 node_219

private theorem node_220 : Checked certificateDivisor 1213 [31, 223, 1213] (16777216/8385469) :=
  .overshoot (by norm_num)

private theorem node_70 : Checked certificateDivisor 991 [31, 223, 607] (8388608/4196191) :=
  .split 1213 [31, 223, 1213] (16777216/8385469)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_71 node_220

private theorem node_221 : Checked certificateDivisor 991 [223, 607, 991] (268435456/134142751) :=
  .overshoot (by norm_num)

private theorem node_69 : Checked certificateDivisor 607 [31, 223, 607] (8388608/4196191) :=
  .split 991 [223, 607, 991] (268435456/134142751)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_70 node_221

private theorem node_61 : Checked certificateDivisor 223 [19, 31, 223] (262144/131347) :=
  .split 607 [31, 223, 607] (8388608/4196191)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_62 node_69

private theorem node_57 : Checked certificateDivisor 151 [7, 19, 31] (8192/4123) :=
  .split 223 [19, 31, 223] (262144/131347)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_58 node_61

private theorem node_222 : Checked certificateDivisor 151 [7, 31, 151] (65536/32767) :=
  .overshoot (by norm_num)

private theorem node_56 : Checked certificateDivisor 127 [7, 19, 31] (8192/4123) :=
  .split 151 [7, 31, 151] (65536/32767)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_57 node_222

private theorem node_223 : Checked certificateDivisor 127 [7, 19, 31, 127] (1048576/523621) :=
  .overshoot (by norm_num)

private theorem node_55 : Checked certificateDivisor 61 [7, 19, 31] (8192/4123) :=
  .split 127 [7, 19, 31, 127] (1048576/523621)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_56 node_223

private theorem node_224 : Checked certificateDivisor 61 [7, 19, 61] (16384/8113) :=
  .overshoot (by norm_num)

private theorem node_54 : Checked certificateDivisor 37 [7, 19, 31] (8192/4123) :=
  .split 61 [7, 19, 61] (16384/8113)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_55 node_224

private theorem node_225 : Checked certificateDivisor 37 [7, 31, 37] (16384/8029) :=
  .overshoot (by norm_num)

private theorem node_53 : Checked certificateDivisor 31 [7, 19, 31] (8192/4123) :=
  .split 37 [7, 31, 37] (16384/8029)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_54 node_225

private theorem node_41 : Checked certificateDivisor 19 [7, 19] (256/133) :=
  .split 31 [7, 19, 31] (8192/4123)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_42 node_53

private theorem node_25 : Checked certificateDivisor 13 [5, 7] (64/35) :=
  .split 19 [7, 19] (256/133)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_26 node_41

private theorem node_231 : Checked certificateDivisor 127 [5, 13] (128/65) :=
  .deficit (by decide +kernel)

private theorem node_232 : Checked certificateDivisor 127 [5, 13, 127] (16384/8255) :=
  .deficit (by decide +kernel)

private theorem node_230 : Checked certificateDivisor 103 [5, 13] (128/65) :=
  .split 127 [5, 13, 127] (16384/8255)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_231 node_232

private theorem node_234 : Checked certificateDivisor 127 [5, 103] (1024/515) :=
  .deficit (by decide +kernel)

private theorem node_235 : Checked certificateDivisor 127 [5, 103, 127] (131072/65405) :=
  .overshoot (by norm_num)

private theorem node_233 : Checked certificateDivisor 103 [5, 103] (1024/515) :=
  .split 127 [5, 103, 127] (131072/65405)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_234 node_235

private theorem node_229 : Checked certificateDivisor 79 [5, 13] (128/65) :=
  .split 103 [5, 103] (1024/515)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_230 node_233

private theorem node_240 : Checked certificateDivisor 631 [13, 79] (2048/1027) :=
  .deficit (by decide +kernel)

private theorem node_242 : Checked certificateDivisor 1663 [13, 631] (16384/8203) :=
  .deficit (by decide +kernel)

private theorem node_243 : Checked certificateDivisor 1663 [631, 1663] (2097152/1049353) :=
  .deficit (by decide +kernel)

private theorem node_241 : Checked certificateDivisor 631 [13, 631] (16384/8203) :=
  .split 1663 [631, 1663] (2097152/1049353)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_242 node_243

private theorem node_239 : Checked certificateDivisor 157 [13, 79] (2048/1027) :=
  .split 631 [13, 631] (16384/8203)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_240 node_241

private theorem node_244 : Checked certificateDivisor 157 [13, 157] (4096/2041) :=
  .overshoot (by norm_num)

private theorem node_238 : Checked certificateDivisor 127 [13, 79] (2048/1027) :=
  .split 157 [13, 157] (4096/2041)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_239 node_244

private theorem node_245 : Checked certificateDivisor 127 [13, 79, 127] (262144/130429) :=
  .overshoot (by norm_num)

private theorem node_237 : Checked certificateDivisor 103 [13, 79] (2048/1027) :=
  .split 127 [13, 79, 127] (262144/130429)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_238 node_245

private theorem node_246 : Checked certificateDivisor 103 [79, 103] (16384/8137) :=
  .overshoot (by norm_num)

private theorem node_236 : Checked certificateDivisor 79 [13, 79] (2048/1027) :=
  .split 103 [79, 103] (16384/8137)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_237 node_246

private theorem node_228 : Checked certificateDivisor 31 [5, 13] (128/65) :=
  .split 79 [13, 79] (2048/1027)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_229 node_236

private theorem node_247 : Checked certificateDivisor 31 [5, 13, 31] (4096/2015) :=
  .overshoot (by norm_num)

private theorem node_227 : Checked certificateDivisor 19 [5, 13] (128/65) :=
  .split 31 [5, 13, 31] (4096/2015)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_228 node_247

private theorem node_248 : Checked certificateDivisor 19 [13, 19] (512/247) :=
  .overshoot (by norm_num)

private theorem node_226 : Checked certificateDivisor 13 [5, 13] (128/65) :=
  .split 19 [13, 19] (512/247)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_227 node_248

private theorem node_24 : Checked certificateDivisor 7 [5, 7] (64/35) :=
  .split 13 [5, 13] (128/65)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_25 node_226

private theorem node_22 : Checked certificateDivisor 5 [5] (8/5) :=
  .split 7 [5, 7] (64/35)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_23 node_24

private theorem node_2 : Checked certificateDivisor 3 [3] (4/3) :=
  .split 5 [5] (8/5)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_3 node_22

private theorem node_0 : Checked certificateDivisor 2 [] 1 :=
  .split 3 [3] (4/3)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) node_1 node_2

theorem checked_certificate : Checked certificateDivisor 2 [] 1 := node_0

#print axioms checked_certificate

end Erdos1052Pure
