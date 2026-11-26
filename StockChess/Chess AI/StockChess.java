import javax.swing.*;
import java.awt.*;
import java.awt.event.*;
import java.util.*;
import java.util.concurrent.*;
import javax.sound.sampled.*;
public class StockChess extends JFrame {
    // Advanced chess audio feedback (procedurally generated; no external files required).
    private volatile boolean soundEnabled = true;
    private volatile float soundVolume = 0.75f;
    private static final int EMPTY = 0;
    private static final int PAWN = 1;
    private static final int KNIGHT = 2;
    private static final int BISHOP = 3;
    private static final int ROOK = 4;
    private static final int QUEEN = 5;
    private static final int KING = 6;
    private static final int WHITE = 1;
    private static final int BLACK = -1;
    private static final int INF = 1_000_000;
    private static final int MATE_SCORE = 900_000;
    private static final int MAX_PLY = 64;
    private static final int WK = 1;
    private static final int WQ = 2;
    private static final int BK = 4;
    private static final int BQ = 8;

    private final int[][] board = new int[8][8];

    private int sideToMove = WHITE;
    private int castlingRights = WK | WQ | BK | BQ;
    private int enPassantRow = -1;
    private int enPassantCol = -1;
    private int halfmoveClock = 0;
    private int fullmoveNumber = 1;
    private boolean playerIsWhite = true;
    private boolean gameOver = false;
    private boolean thinking = false;
    private int selectedRow = -1;
    private int selectedCol = -1;
    private final java.util.List<Move> selectedMoves = new ArrayList<>();
    private Move lastMove = null;
    private int searchDepth = 8;
    private static final long MAX_SEARCH_NODES = 5_000_000L;
    private static final long MAX_SEARCH_TIME_MS = 5_000L;
    private static final long SEARCH_SAFETY_MS = 250L;
    private long searchDeadlineNanos;
    private long nodes;
    private long searchTimeMs;
    private final Move[][] killerMoves = new Move[64][2];
    private final int[][] historyHeuristic = new int[64][64];
    private long searchStart;
    private volatile boolean stopSearch;
    private final Map<Long, TTEntry> transpositionTable = new HashMap<>(1 << 20);
    private final java.util.List<Long> positionHistory = new ArrayList<>();
    private final java.util.List<String> moveHistory = new ArrayList<>();
    private final ExecutorService aiExecutor = Executors.newSingleThreadExecutor();
    private final BoardPanel boardPanel = new BoardPanel();
    private final JLabel statusLabel = new JLabel();
    private final JLabel infoLabel = new JLabel();
    private final DefaultListModel<String> historyModel = new DefaultListModel<>();
    private final JList<String> historyList = new JList<>(historyModel);
    private long zobristHash;
    private static final long[][][] ZOBRIST = new long[2][6][64];
    private static final long[] Z_CASTLING = new long[16];
    private static final long[] Z_EP_FILE = new long[8];
    private static final long Z_SIDE;

    static {
        Random r = new Random(0x5EEDC0DECAFEL);
        for (int s = 0; s < 2; s++)
            for (int p = 0; p < 6; p++)
                for (int sq = 0; sq < 64; sq++)
                    ZOBRIST[s][p][sq] = r.nextLong();
        for (int i = 0; i < 16; i++) Z_CASTLING[i] = r.nextLong();
        for (int i = 0; i < 8; i++) Z_EP_FILE[i] = r.nextLong();
        Z_SIDE = r.nextLong();
    }

    private static final int[] KNIGHT_DR = {-2, -2, -1, -1, 1, 1, 2, 2};
    private static final int[] KNIGHT_DC = {-1, 1, -2, 2, -2, 2, -1, 1};
    private static final int[] KING_DR = {-1, -1, -1, 0, 0, 1, 1, 1};
    private static final int[] KING_DC = {-1, 0, 1, -1, 1, -1, 0, 1};
    private static final int[] BISHOP_DR = {-1, -1, 1, 1};
    private static final int[] BISHOP_DC = {-1, 1, -1, 1};
    private static final int[] ROOK_DR = {-1, 1, 0, 0};
    private static final int[] ROOK_DC = {0, 0, -1, 1};
    private static final int[] PIECE_VALUE = {0, 100, 320, 330, 500, 900, 20000};
    private static final int[][] PST_PAWN = {
            {0, 0, 0, 0, 0, 0, 0, 0},
            {50, 50, 50, 50, 50, 50, 50, 50},
            {10, 10, 20, 30, 30, 20, 10, 10},
            {5, 5, 10, 25, 25, 10, 5, 5},
            {0, 0, 0, 20, 20, 0, 0, 0},
            {5, -5, -10, 0, 0, -10, -5, 5},
            {5, 10, 10, -20, -20, 10, 10, 5},
            {0, 0, 0, 0, 0, 0, 0, 0}
    };
    private static final int[][] PST_KNIGHT = {
            {-50, -40, -30, -30, -30, -30, -40, -50},
            {-40, -20, 0, 5, 5, 0, -20, -40},
            {-30, 5, 10, 15, 15, 10, 5, -30},
            {-30, 0, 15, 20, 20, 15, 0, -30},
            {-30, 5, 15, 20, 20, 15, 5, -30},
            {-30, 0, 10, 15, 15, 10, 0, -30},
            {-40, -20, 0, 0, 0, 0, -20, -40},
            {-50, -40, -30, -30, -30, -30, -40, -50}
    };
    private static final int[][] PST_BISHOP = {
            {-20, -10, -10, -10, -10, -10, -10, -20},
            {-10, 5, 0, 0, 0, 0, 5, -10},
            {-10, 10, 10, 10, 10, 10, 10, -10},
            {-10, 0, 10, 10, 10, 10, 0, -10},
            {-10, 5, 5, 10, 10, 5, 5, -10},
            {-10, 0, 5, 10, 10, 5, 0, -10},
            {-10, 0, 0, 0, 0, 0, 0, -10},
            {-20, -10, -10, -10, -10, -10, -10, -20}
    };
    private static final int[][] PST_ROOK = {
            {0, 0, 5, 10, 10, 5, 0, 0},
            {-5, 0, 0, 0, 0, 0, 0, -5},
            {-5, 0, 0, 0, 0, 0, 0, -5},
            {-5, 0, 0, 0, 0, 0, 0, -5},
            {-5, 0, 0, 0, 0, 0, 0, -5},
            {-5, 0, 0, 0, 0, 0, 0, -5},
            {5, 10, 10, 10, 10, 10, 10, 5},
            {0, 0, 0, 0, 0, 0, 0, 0}
    };
    private static final int[][] PST_QUEEN = {
            {-20, -10, -10, -5, -5, -10, -10, -20},
            {-10, 0, 0, 0, 0, 0, 0, -10},
            {-10, 0, 5, 5, 5, 5, 0, -10},
            {-5, 0, 5, 5, 5, 5, 0, -5},
            {0, 0, 5, 5, 5, 5, 0, -5},
            {-10, 5, 5, 5, 5, 5, 0, -10},
            {-10, 0, 5, 0, 0, 0, 0, -10},
            {-20, -10, -10, -5, -5, -10, -10, -20}
    };
    private static final int[][] PST_KING_MID = {
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -50, -60, -60, -50, -40, -30},
            {-20, -30, -40, -50, -50, -40, -30, -20},
            {-10, -20, -20, -20, -20, -20, -20, -10},
            {20, 20, 0, 0, 0, 0, 20, 20},
            {20, 30, 10, 0, 0, 10, 30, 20}
    };
    private static final int[][] PST_KING_END = {
            {-50, -30, -30, -30, -30, -30, -30, -50},
            {-30, -10, 0, 0, 0, 0, -10, -30},
            {-30, -5, 20, 30, 30, 20, -5, -30},
            {-30, -5, 30, 40, 40, 30, -5, -30},
            {-30, -5, 30, 40, 40, 30, -5, -30},
            {-30, -5, 20, 30, 30, 20, -5, -30},
            {-30, -20, -10, 0, 0, -10, -20, -30},
            {-50, -40, -30, -20, -20, -30, -40, -50}
    };

    public StockChess() {
        chooseColor();
        buildUI();
        newGame();

        if (!playerIsWhite) {
            SwingUtilities.invokeLater(this::requestAIMove);
        }
    }

    private void chooseColor() {
        String[] options = {"White", "Black"};
        int choice = JOptionPane.showOptionDialog(
                null,
                "Choose your color",
                "Stock CHESS - Advanced Java Engine",
                JOptionPane.DEFAULT_OPTION,
                JOptionPane.QUESTION_MESSAGE,
                null,
                options,
                options[0]
        );
        playerIsWhite = choice != 1;
    }

    private void buildUI() {
        setTitle("Stock CHESS - Advanced Java Chess Engine");
        setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
        setMinimumSize(new Dimension(1220, 820));
        setLayout(new BorderLayout(10, 10));
        getContentPane().setBackground(new Color(18, 20, 24));

        add(boardPanel, BorderLayout.CENTER);
        add(buildSidePanel(), BorderLayout.EAST);

        JPanel bottom = new JPanel(new BorderLayout(10, 0));
        bottom.setBorder(BorderFactory.createEmptyBorder(0, 10, 10, 10));
        bottom.setBackground(new Color(18, 20, 24));

        statusLabel.setForeground(Color.WHITE);
        statusLabel.setFont(new Font("Segoe UI", Font.BOLD, 15));

        infoLabel.setForeground(new Color(170, 210, 240));
        infoLabel.setFont(new Font("Consolas", Font.PLAIN, 13));

        bottom.add(statusLabel, BorderLayout.WEST);
        bottom.add(infoLabel, BorderLayout.EAST);
        add(bottom, BorderLayout.SOUTH);

        pack();
        setLocationRelativeTo(null);
    }

    private JPanel buildSidePanel() {
        JPanel panel = new JPanel(new BorderLayout(8, 8));
        panel.setPreferredSize(new Dimension(300, 0));
        panel.setBackground(new Color(30, 34, 40));
        panel.setBorder(BorderFactory.createEmptyBorder(15, 10, 15, 15));

        JLabel title = new JLabel("STOCK CHESS", SwingConstants.CENTER);
        title.setForeground(new Color(255, 200, 70));
        title.setFont(new Font("Segoe UI", Font.BOLD, 22));

        JLabel engine = new JLabel(
                "<html><center>ULTRA ENGINE<br>" +
                        "Alpha-Beta + TT + Quiescence<br>" +
                        "Castling • En-Passant • Promotion</center></html>",
                SwingConstants.CENTER
        );
        engine.setForeground(new Color(110, 210, 255));
        engine.setFont(new Font("Segoe UI", Font.BOLD, 12));

        JPanel top = new JPanel(new GridLayout(2, 1, 0, 5));
        top.setOpaque(false);
        top.add(title);
        top.add(engine);

        historyList.setBackground(new Color(20, 23, 27));
        historyList.setForeground(new Color(235, 235, 235));
        historyList.setFont(new Font("Consolas", Font.PLAIN, 13));
        JScrollPane scroll = new JScrollPane(historyList);
        scroll.setBorder(BorderFactory.createTitledBorder(
                BorderFactory.createLineBorder(new Color(80, 90, 100)),
                "Move History"
        ));

        JButton newGame = new JButton("NEW GAME");
        JButton undo = new JButton("UNDO");
        JButton stop = new JButton("STOP AI");
        JButton sound = new JButton("SOUND: ON");
        sound.addActionListener(e -> {
            soundEnabled = !soundEnabled;
            sound.setText(soundEnabled ? "SOUND: ON" : "SOUND: OFF");
            if (soundEnabled) playUiSound();
        });

        newGame.addActionListener(e -> {
            if (thinking) stopSearch = true;
            newGame();
        });

        undo.addActionListener(e -> undoLastTurn());
        stop.addActionListener(e -> stopSearch = true);

        JPanel buttons = new JPanel(new GridLayout(4, 1, 0, 7));
        buttons.setOpaque(false);
        buttons.add(newGame);
        buttons.add(undo);
        buttons.add(stop);
        buttons.add(sound);

        JComboBox<String> depthBox = new JComboBox<>(new String[]{
                "AI Depth 4", "AI Depth 5", "AI Depth 6", "AI Depth 7", "AI Depth 8", "AI Depth 9"
        });
        depthBox.setSelectedIndex(4);
        depthBox.addActionListener(e -> {
            searchDepth = 4 + depthBox.getSelectedIndex();
        });

        JPanel controls = new JPanel(new BorderLayout(0, 8));
        controls.setOpaque(false);
        controls.add(depthBox, BorderLayout.NORTH);
        controls.add(buttons, BorderLayout.SOUTH);

        JPanel center = new JPanel(new BorderLayout(8, 8));
        center.setOpaque(false);
        center.add(scroll, BorderLayout.CENTER);
        center.add(controls, BorderLayout.SOUTH);

        panel.add(top, BorderLayout.NORTH);
        panel.add(center, BorderLayout.CENTER);

        return panel;
    }

    private void newGame() {
        stopSearch = true;
        thinking = false;
        gameOver = false;
        selectedRow = selectedCol = -1;
        selectedMoves.clear();
        lastMove = null;
        moveHistory.clear();
        historyModel.clear();

        for (int[] row : board) Arrays.fill(row, EMPTY);

        // Black
        board[0] = new int[]{-ROOK, -KNIGHT, -BISHOP, -QUEEN, -KING, -BISHOP, -KNIGHT, -ROOK};
        Arrays.fill(board[1], -PAWN);

        // White
        Arrays.fill(board[6], PAWN);
        board[7] = new int[]{ROOK, KNIGHT, BISHOP, QUEEN, KING, BISHOP, KNIGHT, ROOK};

        sideToMove = WHITE;
        castlingRights = WK | WQ | BK | BQ;
        enPassantRow = enPassantCol = -1;
        halfmoveClock = 0;
        fullmoveNumber = 1;

        zobristHash = computeHash();
        positionHistory.clear();
        positionHistory.add(zobristHash);

        updateStatus();
        boardPanel.repaint();
    }

    private void undoLastTurn() {
        // Lightweight restart-and-replay undo implementation.
        if (moveHistory.isEmpty() || thinking) return;

        int target = Math.max(0, moveHistory.size() - (playerIsWhite ? 2 : 1));
        java.util.List<String> replay = new ArrayList<>(moveHistory.subList(0, target));

        newGame();
        for (String notation : replay) {
            replayNotation(notation);
        }
        updateHistoryUI();
        boardPanel.repaint();
    }

    private void replayNotation(String notation) {
        // Replay only our own generated coordinate notation.
        // Format: e2-e4 or e7-e8=Q
        try {
            String[] parts = notation.split("-");
            if (parts.length != 2) return;
            int[] a = parseSquare(parts[0]);
            String destination = parts[1];
            int promotion = 0;
            if (destination.contains("=")) {
                String[] p = destination.split("=");
                destination = p[0];
                promotion = charToPiece(p[1].charAt(0));
            }
            int[] b = parseSquare(destination);

            java.util.List<Move> moves = generateLegalMoves(sideToMove);
            for (Move m : moves) {
                if (m.fromRow == a[0] && m.fromCol == a[1] &&
                        m.toRow == b[0] && m.toCol == b[1]) {
                    if (promotion != 0) m.promotion = promotion;
                    makeMove(m);
                    return;
                }
            }
        } catch (Exception ignored) {
        }
    }

    private int[] parseSquare(String s) {
        int col = s.charAt(0) - 'a';
        int row = 8 - Character.digit(s.charAt(1), 10);
        return new int[]{row, col};
    }

    private JPanel makeUnused() {
        return new JPanel();
    }

    private class BoardPanel extends JPanel {
        BoardPanel() {
            setPreferredSize(new Dimension(720, 720));
            setBackground(new Color(15, 15, 15));
            addMouseListener(new MouseAdapter() {
                @Override
                public void mouseClicked(MouseEvent e) {
                    handleBoardClick(e);
                }
            });
        }

        @Override
        protected void paintComponent(Graphics g) {
            super.paintComponent(g);
            Graphics2D g2 = (Graphics2D) g.create();
            g2.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
            int size = Math.min(getWidth(), getHeight()) - 30;
            int tile = size / 8;
            int ox = (getWidth() - tile * 8) / 2;
            int oy = (getHeight() - tile * 8) / 2;

            for (int r = 0; r < 8; r++) {
                for (int c = 0; c < 8; c++) {
                    Color light = new Color(238, 238, 210);
                    Color dark = new Color(118, 150, 86);
                    g2.setColor(((r + c) & 1) == 0 ? light : dark);
                    g2.fillRect(ox + c * tile, oy + r * tile, tile, tile);

                    if (lastMove != null &&
                            ((r == lastMove.fromRow && c == lastMove.fromCol) ||
                                    (r == lastMove.toRow && c == lastMove.toCol))) {
                        g2.setColor(new Color(255, 215, 70, 110));
                        g2.fillRect(ox + c * tile, oy + r * tile, tile, tile);
                    }

                    if (r == selectedRow && c == selectedCol) {
                        g2.setColor(new Color(255, 170, 0, 150));
                        g2.fillRect(ox + c * tile, oy + r * tile, tile, tile);
                    }
                }
            }

            // Legal move hints
            for (Move m : selectedMoves) {
                int cx = ox + m.toCol * tile + tile / 2;
                int cy = oy + m.toRow * tile + tile / 2;
                g2.setColor(m.capture ? new Color(220, 60, 60, 170) : new Color(50, 180, 220, 170));
                int radius = Math.max(12, tile / 5);
                g2.fillOval(cx - radius / 2, cy - radius / 2, radius, radius);
            }

            // Coordinates
            g2.setFont(new Font("Segoe UI", Font.BOLD, Math.max(10, tile / 6)));
            for (int c = 0; c < 8; c++) {
                g2.setColor(((7 + c) & 1) == 0 ? new Color(118, 150, 86) : new Color(238, 238, 210));
                g2.drawString(String.valueOf((char) ('a' + c)),
                        ox + c * tile + 4, oy + 8 * tile - 5);
            }
            for (int r = 0; r < 8; r++) {
                g2.setColor(((r) & 1) == 0 ? new Color(118, 150, 86) : new Color(238, 238, 210));
                g2.drawString(String.valueOf(8 - r),
                        ox + 5, oy + r * tile + 15);
            }

            // Pieces
            for (int r = 0; r < 8; r++) {
                for (int c = 0; c < 8; c++) {
                    int p = board[r][c];
                    if (p == EMPTY) continue;

                    String s = pieceSymbol(p);
                    int fontSize = (int) (tile * 0.70);
                    g2.setFont(new Font("Serif", Font.PLAIN, fontSize));
                    FontMetrics fm = g2.getFontMetrics();
                    int x = ox + c * tile + (tile - fm.stringWidth(s)) / 2;
                    int y = oy + r * tile + (tile - fm.getHeight()) / 2 + fm.getAscent();

                    g2.setColor(new Color(0, 0, 0, 150));
                    g2.drawString(s, x + 3, y + 3);

                    g2.setColor(p > 0 ? new Color(250, 245, 225) : new Color(35, 35, 40));
                    g2.drawString(s, x, y);
                }
            }

            if (thinking) {
                g2.setColor(new Color(0, 0, 0, 120));
                g2.fillRoundRect(ox + tile * 2, oy + tile * 3, tile * 4, tile * 2, 20, 20);
                g2.setColor(Color.WHITE);
                g2.setFont(new Font("Segoe UI", Font.BOLD, 24));
                String t = "AI THINKING • 5-SECOND DEEP SEARCH";
                int tw = g2.getFontMetrics().stringWidth(t);
                g2.drawString(t, ox + (tile * 8 - tw) / 2, oy + tile * 4 + 10);
            }

            g2.dispose();
        }
    }

    private String pieceSymbol(int p) {
        switch (p) {
            case PAWN:
                return "♙";
            case KNIGHT:
                return "♘";
            case BISHOP:
                return "♗";
            case ROOK:
                return "♖";
            case QUEEN:
                return "♕";
            case KING:
                return "♔";
            case -PAWN:
                return "♟";
            case -KNIGHT:
                return "♞";
            case -BISHOP:
                return "♝";
            case -ROOK:
                return "♜";
            case -QUEEN:
                return "♛";
            case -KING:
                return "♚";
            default:
                return "";
        }
    }

    private void handleBoardClick(MouseEvent e) {
        if (gameOver || thinking || sideToMove != (playerIsWhite ? WHITE : BLACK)) return;

        int size = Math.min(boardPanel.getWidth(), boardPanel.getHeight()) - 30;
        int tile = size / 8;
        int ox = (boardPanel.getWidth() - tile * 8) / 2;
        int oy = (boardPanel.getHeight() - tile * 8) / 2;

        int col = (e.getX() - ox) / tile;
        int row = (e.getY() - oy) / tile;
        if (row < 0 || row >= 8 || col < 0 || col >= 8) return;

        for (Move m : selectedMoves) {
            if (m.toRow == row && m.toCol == col) {
                if (m.promotion != 0) {
                    choosePromotion(m);
                } else if (Math.abs(board[selectedRow][selectedCol]) == PAWN &&
                        (row == 0 || row == 7)) {
                    choosePromotion(m);
                }

                String notation = moveNotation(m);
                makeMove(m);
                lastMove = m;
                playMoveSound(m);
                moveHistory.add(notation);
                historyModel.addElement((moveHistory.size() + 1) / 2 + ". " + notation);

                selectedRow = selectedCol = -1;
                selectedMoves.clear();
                checkGameStatus();
                afterHumanMove();
                return;
            }
        }

        if (board[row][col] != EMPTY && Integer.signum(board[row][col]) == sideToMove) {
            selectedRow = row;
            selectedCol = col;
            selectedMoves.clear();
            for (Move m : generateLegalMoves(sideToMove)) {
                if (m.fromRow == row && m.fromCol == col) selectedMoves.add(m);
            }
        } else {
            selectedRow = selectedCol = -1;
            selectedMoves.clear();
        }
        boardPanel.repaint();
    }

    private void choosePromotion(Move m) {
        String[] options = {"Queen", "Rook", "Bishop", "Knight"};
        int choice = JOptionPane.showOptionDialog(
                this, "Promote pawn to:", "Promotion",
                JOptionPane.DEFAULT_OPTION, JOptionPane.QUESTION_MESSAGE,
                null, options, options[0]
        );
        m.promotion = new int[]{QUEEN, ROOK, BISHOP, KNIGHT}[Math.max(0, choice)];
    }

    private void afterHumanMove() {
        updateStatus();
        boardPanel.repaint();
        if (!gameOver && sideToMove == (playerIsWhite ? BLACK : WHITE)) {
            javax.swing.Timer timer = new javax.swing.Timer(180, e -> {
                ((javax.swing.Timer) e.getSource()).stop();
                requestAIMove();
            });
            timer.setRepeats(false);
            timer.start();
        }
    }

    private void requestAIMove() {
        if (gameOver || thinking) return;

        thinking = true;
        stopSearch = false;
        statusLabel.setText("AI is calculating...");
        boardPanel.repaint();

        aiExecutor.submit(() -> {
            final Thread searchThread = Thread.currentThread();
            Thread watchdog = new Thread(() -> {
                try {
                    Thread.sleep(Math.max(100L, MAX_SEARCH_TIME_MS - SEARCH_SAFETY_MS));
                    stopSearch = true;
                } catch (InterruptedException ignored) {
                }
            }, "ChessSearchWatchdog");
            watchdog.setDaemon(true);
            watchdog.start();

            Move best = findBestMove(searchDepth);
            watchdog.interrupt();
            SwingUtilities.invokeLater(() -> {
                thinking = false;
                // IMPORTANT: a timeout sets stopSearch=true, but the engine still
                // has a legal fallback move (the best move from the last completed
                // search). Never discard that move just because the timer fired.
                if (best != null && !gameOver) {
                    String notation = moveNotation(best);
                    makeMove(best);
                    lastMove = best;
                    playMoveSound(best);
                    moveHistory.add(notation);
                    historyModel.addElement((moveHistory.size() + 1) / 2 + ". " + notation);
                    checkGameStatus();
                    updateStatus();
                    boardPanel.repaint();
                } else {
                    updateStatus();
                    boardPanel.repaint();
                }
            });
        });
    }

    private Move findBestMove(int maxDepth) {
        nodes = 0;
        searchStart = System.currentTimeMillis();
        searchDeadlineNanos = System.nanoTime() + (MAX_SEARCH_TIME_MS - SEARCH_SAFETY_MS) * 1_000_000L;
        searchTimeMs = 0;
        transpositionTable.clear();
        // Keep history/killer learning between moves; it helps the engine order strong moves faster.

        java.util.List<Move> rootMoves = generateLegalMoves(sideToMove);
        if (rootMoves.isEmpty()) return null;

        Move bestMove = rootMoves.get(0);
        int bestScore = -INF;

        orderMoves(rootMoves, null);

        for (int depth = 1; depth <= maxDepth; depth++) {
            if (stopSearch) break;

            Move iterationBest = null;
            int iterationScore = -INF;

            for (Move m : rootMoves) {
                if (stopSearch) break;

                Undo u = makeMove(m);
                int score = -negamax(depth - 1, -INF, INF, sideToMove, 1);
                unmakeMove(m, u);

                m.score = score;
                if (shouldStopSearch()) {
                    stopSearch = true;
                    break;
                }

                if (score > iterationScore) {
                    iterationScore = score;
                    iterationBest = m;
                }
            }

            if (!stopSearch && iterationBest != null) {
                bestMove = iterationBest;
                bestScore = iterationScore;
                orderMoves(rootMoves, bestMove);
            }
        }

        searchTimeMs = System.currentTimeMillis() - searchStart;
        return bestMove;
    }

    private boolean shouldStopSearch() {
        if (stopSearch) return true;
        if (nodes >= MAX_SEARCH_NODES) return true;
        return System.nanoTime() >= searchDeadlineNanos;
    }

    private int negamax(int depth, int alpha, int beta, int color, int ply) {
        if (shouldStopSearch()) {
            stopSearch = true;
            return 0;
        }
        nodes++;

        if (ply >= MAX_PLY) return color * evaluate();

        if (isThreefoldRepetition() || halfmoveClock >= 100) return 0;

        boolean inCheck = isKingInCheck(sideToMove);

        if (depth <= 0) {
            return color * quiescence(alpha, beta, color, ply);
        }

        long key = zobristHash;
        TTEntry tt = transpositionTable.get(key);
        if (tt != null && tt.depth >= depth) {
            if (tt.flag == 0) return tt.score;
            if (tt.flag == 1 && tt.score > alpha) alpha = tt.score;
            if (tt.flag == 2 && tt.score < beta) beta = tt.score;
            if (alpha >= beta) return tt.score;
        }

        java.util.List<Move> moves = generateLegalMoves(sideToMove);

        if (moves.isEmpty()) {
            if (inCheck) return -MATE_SCORE + ply;
            return 0;
        }

        orderMoves(moves, tt == null ? null : tt.bestMove);

        int originalAlpha = alpha;
        int best = -INF;
        Move bestMove = null;

        for (Move m : moves) {
            Undo u = makeMove(m);
            int score = -negamax(depth - 1, -beta, -alpha, sideToMove, ply + 1);
            unmakeMove(m, u);

            if (score > best) {
                best = score;
                bestMove = m;
            }

            if (score > alpha) alpha = score;
            if (alpha >= beta) {
                if (!m.capture && m.promotion == 0) rememberCutoff(m, ply);
                break;
            }
        }

        int flag = best <= originalAlpha ? 2 : (best >= beta ? 1 : 0);
        transpositionTable.put(key, new TTEntry(depth, best, flag, bestMove));
        return best;
    }

    private int quiescence(int alpha, int beta, int color, int ply) {
        if (shouldStopSearch()) {
            stopSearch = true;
            return 0;
        }
        nodes++;
        if (ply >= MAX_PLY) return color * evaluate();

        // A checked king cannot use a stand-pat score: it must make a legal
        // evasion. Searching captures only while in check misses quiet blocks
        // and king escapes, which can badly distort tactical evaluations.
        boolean inCheck = isKingInCheck(sideToMove);
        int standPat = color * evaluate();
        if (!inCheck) {
            if (standPat >= beta) return beta;
            if (standPat > alpha) alpha = standPat;
        }

        java.util.List<Move> candidates = new ArrayList<>();
        for (Move m : generateLegalMoves(sideToMove)) {
            if (inCheck || m.capture || m.enPassant || m.promotion != 0) {
                candidates.add(m);
            }
        }

        if (inCheck && candidates.isEmpty()) return -MATE_SCORE + ply;
        orderMoves(candidates, null);

        for (Move m : candidates) {
            if (stopSearch) return 0;
            Undo u = makeMove(m);
            int score = -quiescence(-beta, -alpha, -color, ply + 1);
            unmakeMove(m, u);

            if (score >= beta) return beta;
            if (score > alpha) alpha = score;
        }

        return alpha;
    }

    private void orderMoves(java.util.List<Move> moves, Move ttMove) {
        for (Move m : moves) {
            int score = 0;
            if (sameMove(m, ttMove)) score += 2_000_000;
            for (Move[] km : killerMoves) {
                if (sameMove(m, km[0])) {
                    score += 18_000;
                    break;
                }
                if (sameMove(m, km[1])) {
                    score += 12_000;
                    break;
                }
            }
            if (m.capture) score += 100_000 + 10 * capturedValue(m) - PIECE_VALUE[Math.abs(m.piece)];
            if (m.promotion != 0) score += 90_000 + PIECE_VALUE[m.promotion];
            if (m.castle) score += 2_000;
            if (plyForOrdering(m) >= 0) {
                int from = m.fromRow * 8 + m.fromCol;
                int to = m.toRow * 8 + m.toCol;
                score += Math.min(40_000, historyHeuristic[from][to]);
            }
            m.orderScore = score;
        }
        moves.sort((a, b) -> Integer.compare(b.orderScore, a.orderScore));
    }

    private int plyForOrdering(Move m) {
        return 0;
    }

    private void rememberCutoff(Move m, int ply) {
        if (ply < killerMoves.length) {
            if (!sameMove(killerMoves[ply][0], m)) {
                killerMoves[ply][1] = killerMoves[ply][0];
                killerMoves[ply][0] = m;
            }
        }
        int from = m.fromRow * 8 + m.fromCol;
        int to = m.toRow * 8 + m.toCol;
        historyHeuristic[from][to] = Math.min(100_000, historyHeuristic[from][to] + 32);
    }

    private boolean sameMove(Move a, Move b) {
        return a != null && b != null &&
                a.fromRow == b.fromRow && a.fromCol == b.fromCol &&
                a.toRow == b.toRow && a.toCol == b.toCol &&
                a.promotion == b.promotion;
    }

    private int capturedValue(Move m) {
        if (m.enPassant) return PAWN_VALUE();
        return PIECE_VALUE[Math.abs(board[m.toRow][m.toCol])];
    }

    private int PAWN_VALUE() {
        return 100;
    }

    private int pieceValue(Move m) {
        return PIECE_VALUE[Math.abs(m.piece)];
    }

    private java.util.List<Move> generateLegalMoves(int side) {
        java.util.List<Move> pseudo = generatePseudoMoves(side);
        java.util.List<Move> legal = new ArrayList<>(pseudo.size());

        for (Move m : pseudo) {
            Undo u = makeMove(m);
            if (!isKingInCheck(side)) legal.add(m);
            unmakeMove(m, u);
        }
        return legal;
    }

    private java.util.List<Move> generatePseudoMoves(int side) {
        java.util.List<Move> moves = new ArrayList<>();

        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p == EMPTY || Integer.signum(p) != side) continue;

                int type = Math.abs(p);

                if (type == PAWN) generatePawnMoves(r, c, p, moves);
                else if (type == KNIGHT) generateKnightMoves(r, c, p, moves);
                else if (type == BISHOP) generateSlidingMoves(r, c, p, moves, BISHOP_DR, BISHOP_DC);
                else if (type == ROOK) generateSlidingMoves(r, c, p, moves, ROOK_DR, ROOK_DC);
                else if (type == QUEEN) {
                    generateSlidingMoves(r, c, p, moves, BISHOP_DR, BISHOP_DC);
                    generateSlidingMoves(r, c, p, moves, ROOK_DR, ROOK_DC);
                } else if (type == KING) generateKingMoves(r, c, p, moves);
            }
        }
        return moves;
    }

    private void generatePawnMoves(int r, int c, int p, java.util.List<Move> moves) {
        int side = Integer.signum(p);
        int dir = side == WHITE ? -1 : 1;
        int start = side == WHITE ? 6 : 1;
        int promotionRow = side == WHITE ? 0 : 7;

        int nr = r + dir;
        if (inBoard(nr, c) && board[nr][c] == EMPTY) {
            if (nr == promotionRow) addPromotions(r, c, nr, c, p, moves);
            else moves.add(new Move(r, c, nr, c, p));

            if (r == start && board[r + 2 * dir][c] == EMPTY) {
                Move m = new Move(r, c, r + 2 * dir, c, p);
                moves.add(m);
            }
        }

        for (int dc : new int[]{-1, 1}) {
            int nc = c + dc;
            if (!inBoard(nr, nc)) continue;

            if (board[nr][nc] != EMPTY && Integer.signum(board[nr][nc]) != side) {
                if (nr == promotionRow) addPromotions(r, c, nr, nc, p, moves);
                else moves.add(new Move(r, c, nr, nc, p));
            }

            if (nr == enPassantRow && nc == enPassantCol) {
                Move m = new Move(r, c, nr, nc, p);
                m.enPassant = true;
                m.capture = true;
                moves.add(m);
            }
        }
    }

    private void addPromotions(int r, int c, int nr, int nc, int p, java.util.List<Move> moves) {
        for (int q : new int[]{QUEEN, ROOK, BISHOP, KNIGHT}) {
            Move m = new Move(r, c, nr, nc, p);
            m.promotion = q;
            m.capture = board[nr][nc] != EMPTY;
            moves.add(m);
        }
    }

    private void generateKnightMoves(int r, int c, int p, java.util.List<Move> moves) {
        int side = Integer.signum(p);
        for (int i = 0; i < 8; i++) {
            int nr = r + KNIGHT_DR[i], nc = c + KNIGHT_DC[i];
            if (!inBoard(nr, nc)) continue;
            if (board[nr][nc] == EMPTY || Integer.signum(board[nr][nc]) != side) {
                Move m = new Move(r, c, nr, nc, p);
                m.capture = board[nr][nc] != EMPTY;
                moves.add(m);
            }
        }
    }

    private void generateSlidingMoves(int r, int c, int p, java.util.List<Move> moves, int[] dr, int[] dc) {
        int side = Integer.signum(p);
        for (int i = 0; i < dr.length; i++) {
            int nr = r + dr[i], nc = c + dc[i];
            while (inBoard(nr, nc)) {
                if (board[nr][nc] == EMPTY) {
                    moves.add(new Move(r, c, nr, nc, p));
                } else {
                    if (Integer.signum(board[nr][nc]) != side) {
                        Move m = new Move(r, c, nr, nc, p);
                        m.capture = true;
                        moves.add(m);
                    }
                    break;
                }
                nr += dr[i];
                nc += dc[i];
            }
        }
    }

    private void generateKingMoves(int r, int c, int p, java.util.List<Move> moves) {
        int side = Integer.signum(p);
        for (int i = 0; i < 8; i++) {
            int nr = r + KING_DR[i], nc = c + KING_DC[i];
            if (!inBoard(nr, nc)) continue;
            if (board[nr][nc] == EMPTY || Integer.signum(board[nr][nc]) != side) {
                Move m = new Move(r, c, nr, nc, p);
                m.capture = board[nr][nc] != EMPTY;
                moves.add(m);
            }
        }

        // Castling: king may not be in check, cross check, or land in check.
        if (side == WHITE && r == 7 && c == 4) {
            if ((castlingRights & WK) != 0 &&
                    board[7][5] == EMPTY && board[7][6] == EMPTY &&
                    board[7][7] == ROOK &&
                    !isSquareAttacked(7, 4, BLACK) &&
                    !isSquareAttacked(7, 5, BLACK) &&
                    !isSquareAttacked(7, 6, BLACK)) {
                Move m = new Move(7, 4, 7, 6, p);
                m.castle = true;
                moves.add(m);
            }
            if ((castlingRights & WQ) != 0 &&
                    board[7][1] == EMPTY && board[7][2] == EMPTY && board[7][3] == EMPTY &&
                    board[7][0] == ROOK &&
                    !isSquareAttacked(7, 4, BLACK) &&
                    !isSquareAttacked(7, 3, BLACK) &&
                    !isSquareAttacked(7, 2, BLACK)) {
                Move m = new Move(7, 4, 7, 2, p);
                m.castle = true;
                moves.add(m);
            }
        }

        if (side == BLACK && r == 0 && c == 4) {
            if ((castlingRights & BK) != 0 &&
                    board[0][5] == EMPTY && board[0][6] == EMPTY &&
                    board[0][7] == -ROOK &&
                    !isSquareAttacked(0, 4, WHITE) &&
                    !isSquareAttacked(0, 5, WHITE) &&
                    !isSquareAttacked(0, 6, WHITE)) {
                Move m = new Move(0, 4, 0, 6, p);
                m.castle = true;
                moves.add(m);
            }
            if ((castlingRights & BQ) != 0 &&
                    board[0][1] == EMPTY && board[0][2] == EMPTY && board[0][3] == EMPTY &&
                    board[0][0] == -ROOK &&
                    !isSquareAttacked(0, 4, WHITE) &&
                    !isSquareAttacked(0, 3, WHITE) &&
                    !isSquareAttacked(0, 2, WHITE)) {
                Move m = new Move(0, 4, 0, 2, p);
                m.castle = true;
                moves.add(m);
            }
        }
    }

    private boolean isKingInCheck(int side) {
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++)
                if (board[r][c] == side * KING)
                    return isSquareAttacked(r, c, -side);
        return true;
    }

    private boolean isSquareAttacked(int r, int c, int bySide) {
        // Pawn attacks
        int pawnRow = r + (bySide == WHITE ? 1 : -1);
        if (inBoard(pawnRow, c - 1) && board[pawnRow][c - 1] == bySide * PAWN) return true;
        if (inBoard(pawnRow, c + 1) && board[pawnRow][c + 1] == bySide * PAWN) return true;

        // Knights
        for (int i = 0; i < 8; i++) {
            int nr = r + KNIGHT_DR[i], nc = c + KNIGHT_DC[i];
            if (inBoard(nr, nc) && board[nr][nc] == bySide * KNIGHT) return true;
        }

        // Kings
        for (int i = 0; i < 8; i++) {
            int nr = r + KING_DR[i], nc = c + KING_DC[i];
            if (inBoard(nr, nc) && board[nr][nc] == bySide * KING) return true;
        }

        // Bishop / Queen
        for (int i = 0; i < 4; i++) {
            int nr = r + BISHOP_DR[i], nc = c + BISHOP_DC[i];
            while (inBoard(nr, nc)) {
                int p = board[nr][nc];
                if (p != EMPTY) {
                    if (p == bySide * BISHOP || p == bySide * QUEEN) return true;
                    break;
                }
                nr += BISHOP_DR[i];
                nc += BISHOP_DC[i];
            }
        }

        // Rook / Queen
        for (int i = 0; i < 4; i++) {
            int nr = r + ROOK_DR[i], nc = c + ROOK_DC[i];
            while (inBoard(nr, nc)) {
                int p = board[nr][nc];
                if (p != EMPTY) {
                    if (p == bySide * ROOK || p == bySide * QUEEN) return true;
                    break;
                }
                nr += ROOK_DR[i];
                nc += ROOK_DC[i];
            }
        }

        return false;
    }

    private Undo makeMove(Move m) {
        Undo u = new Undo();
        u.castlingRights = castlingRights;
        u.epRow = enPassantRow;
        u.epCol = enPassantCol;
        u.halfmove = halfmoveClock;
        u.fullmove = fullmoveNumber;
        u.hash = zobristHash;
        u.captured = board[m.toRow][m.toCol];

        int movingPiece = board[m.fromRow][m.fromCol];
        u.movingPiece = movingPiece;

        board[m.fromRow][m.fromCol] = EMPTY;
        board[m.toRow][m.toCol] = movingPiece;

        if (m.enPassant) {
            int capturedRow = m.toRow + (movingPiece > 0 ? 1 : -1);
            u.captured = board[capturedRow][m.toCol];
            board[capturedRow][m.toCol] = EMPTY;
        }

        if (m.promotion != 0) {
            board[m.toRow][m.toCol] = Integer.signum(movingPiece) * m.promotion;
        }

        if (m.castle) {
            if (m.toCol == 6) {
                board[m.toRow][5] = board[m.toRow][7];
                board[m.toRow][7] = EMPTY;
            } else if (m.toCol == 2) {
                board[m.toRow][3] = board[m.toRow][0];
                board[m.toRow][0] = EMPTY;
            }
        }

        updateCastlingRights(m, movingPiece, u.captured);

        enPassantRow = enPassantCol = -1;
        if (Math.abs(movingPiece) == PAWN && Math.abs(m.toRow - m.fromRow) == 2) {
            enPassantRow = (m.fromRow + m.toRow) / 2;
            enPassantCol = m.fromCol;
        }

        if (Math.abs(movingPiece) == PAWN || u.captured != EMPTY) halfmoveClock = 0;
        else halfmoveClock++;

        if (sideToMove == BLACK) fullmoveNumber++;
        sideToMove = -sideToMove;

        zobristHash = computeHash();
        positionHistory.add(zobristHash);

        return u;
    }

    private void unmakeMove(Move m, Undo u) {
        sideToMove = -sideToMove;
        if (!positionHistory.isEmpty()) positionHistory.remove(positionHistory.size() - 1);

        board[m.fromRow][m.fromCol] = u.movingPiece;
        board[m.toRow][m.toCol] = u.captured;

        if (m.enPassant) {
            board[m.toRow][m.toCol] = EMPTY;
            int capturedRow = m.toRow + (u.movingPiece > 0 ? 1 : -1);
            board[capturedRow][m.toCol] = u.captured;
        }

        if (m.promotion != 0) {
            board[m.fromRow][m.fromCol] = u.movingPiece;
        }

        if (m.castle) {
            if (m.toCol == 6) {
                board[m.toRow][7] = board[m.toRow][5];
                board[m.toRow][5] = EMPTY;
            } else if (m.toCol == 2) {
                board[m.toRow][0] = board[m.toRow][3];
                board[m.toRow][3] = EMPTY;
            }
        }

        castlingRights = u.castlingRights;
        enPassantRow = u.epRow;
        enPassantCol = u.epCol;
        halfmoveClock = u.halfmove;
        fullmoveNumber = u.fullmove;
        zobristHash = u.hash;
    }

    private void updateCastlingRights(Move m, int movingPiece, int captured) {
        if (movingPiece == KING) castlingRights &= ~(WK | WQ);
        if (movingPiece == -KING) castlingRights &= ~(BK | BQ);

        if (movingPiece == ROOK && m.fromRow == 7 && m.fromCol == 0) castlingRights &= ~WQ;
        if (movingPiece == ROOK && m.fromRow == 7 && m.fromCol == 7) castlingRights &= ~WK;
        if (movingPiece == -ROOK && m.fromRow == 0 && m.fromCol == 0) castlingRights &= ~BQ;
        if (movingPiece == -ROOK && m.fromRow == 0 && m.fromCol == 7) castlingRights &= ~BK;

        if (captured == ROOK && m.toRow == 7 && m.toCol == 0) castlingRights &= ~WQ;
        if (captured == ROOK && m.toRow == 7 && m.toCol == 7) castlingRights &= ~WK;
        if (captured == -ROOK && m.toRow == 0 && m.toCol == 0) castlingRights &= ~BQ;
        if (captured == -ROOK && m.toRow == 0 && m.toCol == 7) castlingRights &= ~BK;
    }

    private long computeHash() {
        long h = 0;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p != 0) {
                    int s = p > 0 ? 0 : 1;
                    h ^= ZOBRIST[s][Math.abs(p) - 1][r * 8 + c];
                }
            }
        h ^= Z_CASTLING[castlingRights];
        if (enPassantCol >= 0) h ^= Z_EP_FILE[enPassantCol];
        if (sideToMove == BLACK) h ^= Z_SIDE;
        return h;
    }

    private boolean isThreefoldRepetition() {
        int count = 0;
        for (long h : positionHistory) if (h == zobristHash) count++;
        return count >= 3;
    }

    private boolean checkInsufficientMaterial() {
        int bishops = 0, knights = 0, others = 0;
        int bishopColor = -1;
        boolean sameBishopColor = true;

        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p == 0 || Math.abs(p) == KING) continue;
                if (Math.abs(p) == BISHOP) {
                    bishops++;
                    int color = (r + c) & 1;
                    if (bishopColor == -1) bishopColor = color;
                    else if (bishopColor != color) sameBishopColor = false;
                } else if (Math.abs(p) == KNIGHT) knights++;
                else others++;
            }

        if (others > 0) return false;
        if (bishops == 0 && knights <= 2) return true;
        if (knights == 0 && bishops > 0 && sameBishopColor) return true;
        return bishops + knights <= 1;
    }

    private int evaluate() {
        int white = 0, black = 0;
        int whiteBishops = 0, blackBishops = 0;
        int whitePawns = 0, blackPawns = 0;
        int whiteRooks = 0, blackRooks = 0;
        int phase = 0;

        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p == 0) continue;

                int type = Math.abs(p);
                int value = PIECE_VALUE[type];
                int pst = pieceSquare(type, r, c, p > 0);

                if (p > 0) {
                    white += value + pst;
                    if (type == BISHOP) whiteBishops++;
                    if (type == PAWN) whitePawns++;
                    if (type == ROOK) whiteRooks++;
                } else {
                    black += value + pst;
                    if (type == BISHOP) blackBishops++;
                    if (type == PAWN) blackPawns++;
                    if (type == ROOK) blackRooks++;
                }

                if (type == KNIGHT || type == BISHOP) phase += 1;
                if (type == ROOK) phase += 2;
                if (type == QUEEN) phase += 4;
            }

        int score = white - black;

        score += (whiteBishops >= 2 ? 35 : 0);
        score -= (blackBishops >= 2 ? 35 : 0);

        score += pawnStructure(WHITE);
        score -= pawnStructure(BLACK);

        score += passedPawns(WHITE);
        score -= passedPawns(BLACK);

        score += mobility(WHITE);
        score -= mobility(BLACK);

        score += kingSafety(WHITE);
        score -= kingSafety(BLACK);

        // Rook on open/semi-open file bonus.
        score += rookFileBonus(WHITE);
        score -= rookFileBonus(BLACK);

        return score;
    }

    private int pieceSquare(int type, int r, int c, boolean white) {
        int rr = white ? r : 7 - r;
        switch (type) {
            case PAWN:
                return PST_PAWN[rr][c];
            case KNIGHT:
                return PST_KNIGHT[rr][c];
            case BISHOP:
                return PST_BISHOP[rr][c];
            case ROOK:
                return PST_ROOK[rr][c];
            case QUEEN:
                return PST_QUEEN[rr][c];
            case KING:
                return endgamePhase() ? PST_KING_END[rr][c] : PST_KING_MID[rr][c];
            default:
                return 0;
        }
    }

    private boolean endgamePhase() {
        int nonPawn = 0;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                int t = Math.abs(board[r][c]);
                if (t >= 2 && t <= 5) nonPawn++;
            }
        return nonPawn <= 4;
    }

    private int pawnStructure(int side) {
        int score = 0;
        for (int c = 0; c < 8; c++) {
            int count = 0;
            for (int r = 0; r < 8; r++) if (board[r][c] == side * PAWN) count++;

            if (count > 1) score += side == -1 ? -15 * (count - 1) : 15 * (count - 1);

            if (count == 0) {
                boolean adjacent = false;
                for (int cc : new int[]{c - 1, c + 1}) {
                    if (cc >= 0 && cc < 8)
                        for (int r = 0; r < 8; r++)
                            if (board[r][cc] == side * PAWN) adjacent = true;
                }
                if (adjacent) score += side == WHITE ? 4 : -4;
            }
        }
        return score;
    }

    private int passedPawns(int side) {
        int score = 0;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                if (board[r][c] != side * PAWN) continue;

                boolean blocked = false;
                for (int cc = Math.max(0, c - 1); cc <= Math.min(7, c + 1); cc++) {
                    if (side == WHITE) {
                        for (int rr = r - 1; rr >= 0; rr--) if (board[rr][cc] == -PAWN) blocked = true;
                    } else {
                        for (int rr = r + 1; rr < 8; rr++) if (board[rr][cc] == PAWN) blocked = true;
                    }
                }
                if (!blocked) {
                    int advance = side == WHITE ? 6 - r : r - 1;
                    score += 12 + advance * 8;
                }
            }
        return side == WHITE ? score : -score;
    }

    private int mobility(int side) {
        int count = 0;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                if (Integer.signum(board[r][c]) == side) {
                    int t = Math.abs(board[r][c]);
                    if (t == KNIGHT || t == BISHOP || t == ROOK || t == QUEEN) {
                        count += pseudoMobility(r, c);
                    }
                }
            }
        return side == WHITE ? count * 2 : -count * 2;
    }

    private int pseudoMobility(int r, int c) {
        int p = board[r][c], t = Math.abs(p), side = Integer.signum(p), count = 0;
        if (t == KNIGHT) {
            for (int i = 0; i < 8; i++) {
                int nr = r + KNIGHT_DR[i], nc = c + KNIGHT_DC[i];
                if (inBoard(nr, nc) && (board[nr][nc] == 0 || Integer.signum(board[nr][nc]) != side)) count++;
            }
        } else if (t == BISHOP || t == ROOK || t == QUEEN) {
            int[][] dirs = t == BISHOP ?
                    new int[][]{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}} :
                    t == ROOK ?
                            new int[][]{{-1, 0}, {1, 0}, {0, -1}, {0, 1}} :
                            new int[][]{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}, {-1, 0}, {1, 0}, {0, -1}, {0, 1}};
            for (int[] d : dirs) {
                int nr = r + d[0], nc = c + d[1];
                while (inBoard(nr, nc)) {
                    if (board[nr][nc] == 0) count++;
                    else {
                        if (Integer.signum(board[nr][nc]) != side) count++;
                        break;
                    }
                    nr += d[0];
                    nc += d[1];
                }
            }
        }
        return count;
    }

    private int kingSafety(int side) {
        int kr = -1, kc = -1;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++)
                if (board[r][c] == side * KING) {
                    kr = r;
                    kc = c;
                }

        if (kr < 0) return -MATE_SCORE;

        int score = 0;
        for (int dc = -1; dc <= 1; dc++) {
            int c = kc + dc;
            if (c < 0 || c > 7) continue;
            int pawnRow = side == WHITE ? kr - 1 : kr + 1;
            if (inBoard(pawnRow, c) && board[pawnRow][c] == side * PAWN) score += 12;
        }
        if (isSquareAttacked(kr, kc, -side)) score -= 45;
        return side == WHITE ? score : -score;
    }

    private int rookFileBonus(int side) {
        int score = 0;
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 8; c++) {
                if (board[r][c] != side * ROOK) continue;
                boolean ownPawn = false, enemyPawn = false;
                for (int rr = 0; rr < 8; rr++) {
                    if (board[rr][c] == side * PAWN) ownPawn = true;
                    if (board[rr][c] == -side * PAWN) enemyPawn = true;
                }
                if (!ownPawn && !enemyPawn) score += 20;
                else if (!ownPawn) score += 10;
            }
        return side == WHITE ? score : -score;
    }

    private void checkGameStatus() {
        java.util.List<Move> legal = generateLegalMoves(sideToMove);

        if (legal.isEmpty()) {
            gameOver = true;
            if (isKingInCheck(sideToMove)) {
                boolean playerWon = sideToMove != (playerIsWhite ? WHITE : BLACK);
                String result = playerWon ? "YOU WIN!" : "AI WINS!";
                statusLabel.setText(result);
                infoLabel.setText("CHECKMATE — " + result);
                playGameEndSound(playerWon);
                JOptionPane.showMessageDialog(this,
                        "CHECKMATE!\n" + result,
                        "Game Over", JOptionPane.INFORMATION_MESSAGE);
            } else {
                statusLabel.setText("DRAW");
                infoLabel.setText("STALEMATE — Draw");
                playDrawSound();
                JOptionPane.showMessageDialog(this,
                        "STALEMATE!\nDraw.",
                        "Game Over", JOptionPane.INFORMATION_MESSAGE);
            }
            boardPanel.repaint();
            return;
        }

        if (halfmoveClock >= 100) {
            gameOver = true;
            statusLabel.setText("DRAW");
            infoLabel.setText("Fifty-move rule");
            playDrawSound();
            JOptionPane.showMessageDialog(this, "Draw by the fifty-move rule.");
            return;
        }

        if (isThreefoldRepetition()) {
            gameOver = true;
            statusLabel.setText("DRAW");
            infoLabel.setText("Threefold repetition");
            playDrawSound();
            JOptionPane.showMessageDialog(this, "Draw by threefold repetition.");
            return;
        }

        if (checkInsufficientMaterial()) {
            gameOver = true;
            statusLabel.setText("DRAW");
            infoLabel.setText("Insufficient material");
            playDrawSound();
            JOptionPane.showMessageDialog(this, "Draw by insufficient material.");
            return;
        }

        if (isKingInCheck(sideToMove)) {
            playCheckSound();
        }
        updateStatus();
    }

    // ---- Advanced audio system ----
    private void playMoveSound(Move m) {
        if (m == null || !soundEnabled) return;
        if (m.castle) {
            playToneSequence(new double[]{520, 660, 784}, new int[]{55, 65, 90});
        } else if (m.capture || m.enPassant) {
            playToneSequence(new double[]{300, 220}, new int[]{65, 95});
        } else if (m.promotion != 0) {
            playToneSequence(new double[]{440, 554, 659, 880}, new int[]{55, 55, 65, 110});
        } else {
            playToneSequence(new double[]{430}, new int[]{65});
        }
    }

    private void playCheckSound() {
        if (!soundEnabled) return;
        playToneSequence(new double[]{740, 988}, new int[]{70, 105});
    }

    private void playGameEndSound(boolean playerWon) {
        if (!soundEnabled) return;
        if (playerWon) {
            playToneSequence(new double[]{523.25, 659.25, 783.99, 1046.50},
                    new int[]{90, 90, 90, 190});
        } else {
            playToneSequence(new double[]{392.00, 329.63, 261.63, 196.00},
                    new int[]{110, 110, 120, 230});
        }
    }

    private void playDrawSound() {
        if (!soundEnabled) return;
        playToneSequence(new double[]{440, 370, 440}, new int[]{100, 120, 160});
    }

    private void playUiSound() {
        playToneSequence(new double[]{880}, new int[]{45});
    }

    private void playToneSequence(double[] frequencies, int[] durations) {
        Thread t = new Thread(() -> {
            try {
                for (int i = 0; i < frequencies.length && i < durations.length; i++) {
                    playTone(frequencies[i], durations[i]);
                    Thread.sleep(8);
                }
            } catch (Exception ignored) {
            }
        }, "ChessSound");
        t.setDaemon(true);
        t.start();
    }

    private void playTone(double frequency, int millis) throws Exception {
        final float sampleRate = 44100f;
        final int samples = Math.max(1, (int) (sampleRate * millis / 1000.0));
        byte[] data = new byte[samples];
        for (int i = 0; i < samples; i++) {
            double attack = Math.min(1.0, i / (sampleRate * 0.006));
            double release = Math.min(1.0, (samples - i) / (sampleRate * 0.014));
            double envelope = attack * release;
            double wave = Math.sin(2.0 * Math.PI * frequency * i / sampleRate);
            data[i] = (byte) (wave * 60 * soundVolume * envelope);
        }
        AudioFormat format = new AudioFormat(sampleRate, 8, 1, true, false);
        try (SourceDataLine line = AudioSystem.getSourceDataLine(format)) {
            line.open(format);
            line.start();
            line.write(data, 0, data.length);
            line.drain();
        }
    }

    private void makeMoveAndRecord(Move m) {
        String notation = moveNotation(m);
        makeMove(m);
        lastMove = m;
        moveHistory.add(notation);
        historyModel.addElement(((moveHistory.size() + 1) / 2) + ". " + notation);
        checkGameStatus();
    }

    private String moveNotation(Move m) {
        String s = square(m.fromRow, m.fromCol) + "-" + square(m.toRow, m.toCol);
        if (m.promotion != 0) s += "=" + pieceLetter(m.promotion);
        return s;
    }

    private String square(int r, int c) {
        return "" + (char) ('a' + c) + (8 - r);
    }

    private String pieceLetter(int p) {
        return p == QUEEN ? "Q" : p == ROOK ? "R" : p == BISHOP ? "B" : "N";
    }
    private int charToPiece(char ch) {
        switch (Character.toUpperCase(ch)) {
            case 'Q':
                return QUEEN;
            case 'R':
                return ROOK;
            case 'B':
                return BISHOP;
            case 'N':
                return KNIGHT;
            default:
                return QUEEN;
        }
    }
    private void updateHistoryUI() {
        historyModel.clear();
        for (int i = 0; i < moveHistory.size(); i++)
            historyModel.addElement((i / 2 + 1) + (i % 2 == 0 ? ". " : "... ") + moveHistory.get(i));
    }
    private void updateStatus() {
        String turn = sideToMove == WHITE ? "White" : "Black";
        String check = isKingInCheck(sideToMove) ? "  CHECK!" : "";
        statusLabel.setText((gameOver ? "GAME OVER — " : "") + "Turn: " + turn + check);
        infoLabel.setText("Depth " + searchDepth + "  |  Nodes " + nodes + " / 5,000,000  |  Time " + searchTimeMs + " ms / 5,000 ms" +
                "  |  Halfmove " + halfmoveClock + "  |  " + (playerIsWhite ? "You: White" : "You: Black"));
    }
    private boolean inBoard(int r, int c) {
        return r >= 0 && r < 8 && c >= 0 && c < 8;
    }
    private class Move {
        int fromRow, fromCol, toRow, toCol;
        int piece;
        int promotion = 0;
        boolean capture = false;
        boolean enPassant = false;
        boolean castle = false;
        int score = 0;
        int orderScore = 0;

        Move(int fr, int fc, int tr, int tc, int p) {
            fromRow = fr;
            fromCol = fc;
            toRow = tr;
            toCol = tc;
            piece = p;
        }
    }
    private class Undo {
        int captured;
        int movingPiece;
        int castlingRights;
        int epRow, epCol;
        int halfmove, fullmove;
        long hash;
    }
    private class TTEntry {
        int depth;
        int score;
        int flag; // 0 exact, 1 lower, 2 upper
        Move bestMove;

        TTEntry(int depth, int score, int flag, Move bestMove) {
            this.depth = depth;
            this.score = score;
            this.flag = flag;
            this.bestMove = bestMove;
        }
    }

    @Override
    public void dispose() {
        stopSearch = true;
        aiExecutor.shutdownNow();
        super.dispose();
    }

    public static void main(String[] args) {
        SwingUtilities.invokeLater(() -> {
            StockChess engine = new StockChess();
            engine.setVisible(true);
        });
    }
}