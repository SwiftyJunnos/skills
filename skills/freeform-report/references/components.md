# Freeform HTML 보고서 컴포넌트·팔레트·카피 레퍼런스

[`assets/report-template.html`](../assets/report-template.html)의 CSS 클래스와 짝을 이루는 마크업 패턴과 스타일 규칙이다.

## 1. 팔레트와 이중 인코딩

모든 색상은 `.board` 스코프 변수로 선언한다.

| 역할 | 변수 / 클래스 | Hex | 비고 |
|---|---|---|---|
| 본문 잉크 | `--ink` | `#111` | 다크 호스트 격리 필수 |
| 보조 텍스트 | `--mut` | `#5c5f66` | 각주, 단위, 부제목 |
| 기준 1 (주 엔진) | `--bl` / `.bl` | `#5BC4F7` | 연한 변형 `--lb #CFECFC`. 점/선 차트 원형(`50%`) |
| 기준 2 (보조 엔진) | `--gr` / `.gr` | `#62C466` | 점/선 차트 원형(`50%`) |
| 기준 3 / 기타 | `--pu` / `.pu` | `#B79AF2` | 보조 계열 |
| 중립 / 비강조 | `--gy` / `.gy` | `#B9BEC7` | 기준선, 변경 없는 구간 |
| 후보 1 (주 추천) | `--or` / `.or` | `#F5924A` | 연한 변형 `--ol #FBCFA8`(단일 스레드 등). 사각형(`3px`) |
| 후보 2 | `--pk` / `.pk` | `#D6559B` | `#62C466`과 적록 색약 ΔE >= 14 검증. 사각형(`3px`) |
| 후보 3 | `--te` / `.te` | `#6E7FE8` | 연한 변형 `--tl #C3CBF7`. `#5BC4F7`과 ΔE >= 16 검증. 사각형(`3px`) |
| 후보 4 / 보조 | `--ro` / `.ro` | `#D9694F` | S5 등 별도 단계 강조 |
| 포스트잇 | `.note` | `#FFF1A8` | 메커니즘 해설, 1~2문단 |
| 예외 하이라이트 | `mark` | `#FFE77A` | 표의 오차/실패 셀, 깨진 텍스트 구간 |
| 판정 알약 | `.pill.ok` / `.hold` / `.mix` | `#CDEFCF` / `#FFF1A8` / `#CFECFC` | 교체·통과 / 보류·재측정 / 조건부·분할 |

- 점 차트(`.dr`)나 선 차트(`.lc`)에서 기준 계열과 후보 계열을 함께 표시할 때는 범례에 `.lg.o`를 붙여 기준 계열 아이콘도 원형으로 통일하고, `.cap`에 `"동그라미는 현행, 네모는 후보입니다."`처럼 모양 규칙을 한 줄 밝힌다.

## 2. 컴포넌트 마크업 패턴

### 환경·조건 스펙 카드 (`.envs` / `.hd` + `.call`)
```html
<!-- 문서 상단: 현행 vs 후보 2열 환경 스펙 -->
<div class="envs">
  <div class="call">
    <div><span class="k">엔진 A</span>: <span class="v">1.0.0</span></div>
    <div><span class="k">CPU</span>: <span class="v">Xeon Silver 4310 ×2, 48스레드</span></div>
    <div><span class="k">측정</span>: <span class="v">5회 중앙값</span></div>
  </div>
  <div class="call">
    <div><span class="k">후보 B</span>: <span class="v">0.7.1</span></div>
    <div><span class="k">후보 C</span>: <span class="v">0.48.0</span></div>
  </div>
</div>

<!-- 섹션 내부: 큰 색상 박스 없이 점선 스펙 카드만 좌측 정렬 -->
<div class="hd">
  <div class="call">
    <div><span class="k">현행</span>: <span class="v">엔진 A</span></div>
    <div><span class="k">후보</span>: <span class="v">후보 B · 후보 C</span></div>
  </div>
</div>
```

### 작업 설명란 (`.vds` > `.tr`)
단계·카테고리 코드(`S1`–`S5` 등)가 있으면 첫 번째 섹션으로 배치해 독자가 용어를 먼저 이해하게 한다.
```html
<section>
  <h2>엔진이 하는 일, 다섯 가지.</h2>
  <p class="desc">파이프라인에서 각 단계가 맡는 작업입니다. 아래 비교 제목 옆에도 같은 번호를 붙였습니다.</p>
  <div class="vds">
    <div class="tr">
      <div class="vs"><span class="chip or">S1</span><b>열기·메타</b></div>
      <div>
        <strong>PDF를 열어 쪽수와 크기를 확인합니다.</strong>
        <p>깨진 파일과 암호화 파일을 먼저 걸러내고 문서 정보를 읽습니다.</p>
      </div>
      <dl><dt>결과</dt><dd>쪽수, 크기, 메타</dd><dt>지금</dt><dd>pypdf → PDFium</dd></dl>
    </div>
  </div>
</section>
```

### 판정 요약 목록 (`.vds` > `.vd`)
```html
<div class="vds">
  <div class="vd">
    <div class="vs"><span class="chip or">S1</span><b>열기·메타</b></div>
    <div class="vb">
      <span class="pill ok">✓ 교체 후보</span>
      <strong><code>hayro-syntax</code> 16~44배 빠름</strong>
      <p>스레드를 늘려도 잠금 없이 선형 확장됩니다. 암호화·손상 파일 검증은 추가 필요합니다.</p>
    </div>
  </div>
</div>
```

### 단계 태그가 붙은 섹션 제목 (`h2.tk`)
```html
<h2 class="tk">
  모든 문서를 1 ms 안에.
  <span><span class="chip or">S1</span>PDF를 열어 쪽수·크기 확인</span>
</h2>
```

### 비중 분할 막대 + 조건부 경로 (`.seg`, `.cond`)
```html
<div class="lg">
  <span><i class="bl"></i>렌더링</span>
  <span><i class="pu"></i>글자 추출</span>
  <span><i class="gr"></i>메타·양식</span>
</div>
<div class="seg">
  <i class="bl" style="width:73.4%"><b>렌더링 73%</b><span>2,577 ms</span></i>
  <i class="pu" style="width:25.7%"><b>글자 26%</b><span>901 ms</span></i>
  <i class="gr" style="width:0.9%"></i>
</div>
<!-- 선택: 조건부로 추가 실행되는 경로를 같은 축척의 점선 막대로 표현 -->
<div class="cond">
  <i style="width:38.9%"></i>
  <span>조건부 동일성 검사 <b>+1,366 ms</b> (프리훅 발동 시에만 실행)</span>
</div>
```

### 수평 비교 막대 (`.row` > `.bars` + `.x`)
같은 자릿수(보통 1~30배 이내) 비교에 쓴다. 막대 너비는 `calc((100% - 92px) * ratio)`로 잡아 오른쪽 숫자 라벨(`<b>`)과 절대 겹치지 않게 한다.
```html
<div class="lg">
  <span><i class="bl"></i>현행</span>
  <span><i class="or"></i>후보</span>
</div>
<div class="row">
  <div class="rl">IBK 제안요청서<small>110쪽</small></div>
  <div class="bars">
    <div class="track" title="현행 중앙값 2,576.8 ms · 3회">
      <i class="bl" style="width:calc((100% - 92px)*0.711)"></i><b>23.4</b>
    </div>
    <div class="track" title="후보 중앙값 658.4 ms · 3회">
      <i class="or" style="width:calc((100% - 92px)*0.182)"></i><b>6.0</b>
    </div>
  </div>
  <div class="x">3.9배</div>
</div>
```

### 로그 눈금 점 차트 (`.dr` + `.ax`)
10배~1,000배 이상 자릿수 격차가 커서 선형 막대가 뭉개질 때 쓴다.
- 좌표 계산: `x% = (log10(v) - minExp) / (maxExp - minExp) * 100`.
- 값 라벨은 왼쪽(`.ln b.l`) 또는 오른쪽(`.ln b.r`) 중 빈 공간 쪽에 배치한다.
```html
<div class="row ax">
  <div class="rl"></div>
  <div class="plot">
    <span style="left:0%">0.1</span>
    <span style="left:50%">1</span>
    <span style="left:100%">10 ms</span>
  </div>
  <div class="x"></div>
</div>
<div class="row dr">
  <div class="rl">IBK 제안요청서<small>110쪽</small></div>
  <div class="plot">
    <u style="left:0%"></u><u style="left:50%"></u><u style="left:100%"></u>
    <div class="ln">
      <s class="gr" style="left:100%" title="pypdf 17.67 ms"></s>
      <b class="l" style="right:calc(100% - 100% + 12px)">17.7</b>
    </div>
    <div class="ln">
      <s class="or" style="left:36%" title="hayro 0.52 ms"></s>
      <b class="r" style="left:calc(36% + 12px)">0.52</b>
    </div>
  </div>
  <div class="x">34배</div>
</div>
```

### SVG 로그 선 차트 + 포스트잇 해설 (`.conc` > `.lc` + `.note`)
스레드 수(1 → 4 → 8)나 입력 크기별 추이를 보여준다. 우측 끝 라벨(`.el`)이 서로 겹치면 생성 스크립트에서 최소 `18px` 간격으로 세로 보정(nudge)한다.
```html
<div class="conc">
  <div class="lc">
    <div class="la">
      <svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">
        <path class="g" d="M0 0H100"/><path class="g" d="M0 50H100"/><path class="g" d="M0 100H100"/>
        <path class="s-or" d="M0 24 L50 8 L100 2"/>
        <path class="s-gr" d="M0 78 L50 84 L100 86"/>
      </svg>
      <s class="or" style="left:0%;top:24%" title="1스레드: 2,477/s"></s>
      <s class="or" style="left:50%;top:8%" title="4스레드: 7,580/s"></s>
      <s class="or" style="left:100%;top:2%" title="8스레드: 10,959/s"></s>
      <span class="sl" style="top:77px">2,477</span>
      <span class="el" style="top:10px"><b>10,959</b> hayro</span>
      <em style="left:0">스레드 1개</em><em style="left:50%">4개</em><em style="left:100%">8개</em>
    </div>
  </div>
  <div class="note">
    <p>스레드 8개에서 <b>4.4배</b>까지 선형 확장됩니다. 전역 잠금이 없기 때문입니다.</p>
    <p>기존 파이썬 경로는 GIL 경합으로 오히려 느려집니다.</p>
  </div>
</div>
```

### 품질·예외 표 + 텍스트 발췌 비교 (`table.kr.q`, `.sns` > `.sn`)
정상 셀은 담백하게 두고, 오차·오류 셀만 `<mark>`로 강조한다. 실제 텍스트 차이를 보여줄 때는 `.sns` 2열 점선 카드 안에 깨진 구간만 `<mark>`로 감싼다.
```html
<div class="tw">
  <table class="kr q">
    <thead>
      <tr><th>문서</th><th class="n">기준</th><th class="n">후보 A</th><th class="n">후보 B</th></tr>
    </thead>
    <tbody>
      <tr>
        <td>IBK 제안요청서<small>110쪽</small></td>
        <td class="n"><b>48,088</b></td>
        <td class="n">48,088<small>일치</small></td>
        <td class="n"><mark>49,751</mark><small>+1,663</small></td>
      </tr>
    </tbody>
  </table>
</div>
```

## 3. 헤드라인 카피라이팅 기준

- **좋음 (선언형 + 실측 근거)**:
  - `Q-OCR PDF 엔진. Rust로 다시 재다.`
  - `전부 바꾸진 않습니다. 확실히 빨라지는 곳부터.`
  - `긴 문서는 hayro로 빠르게. 무거운 그림은 PDFium으로.`
  - `3.1배 더 빠른 변환. 22% 더 커진 용량.`
- **적절한 1회성 유머 (농담이 곧 사실일 때)**:
  - `체크박스 속도 테스트. 체크박스는 없었습니다.`
  - `13쪽이 22쪽보다 9.3배 오래. 얇다고 얕보지 마세요.`
- **지양 (과한 농담 남발 또는 공허한 미사여구)**:
  - 모든 섹션마다 말장난 넣기 (`기분 좋게 녹슬다`, `종이치고는 바쁩니다`, `세종대왕님 안심하세요`를 한 문서에 동시 사용)
  - 근거 없는 홍보 문구 (`혁신적인 차세대 엔진 아키텍처의 도약`)
